//! An interpreter for the basic-block IR, and the differential test of SSA construction and the
//! optimizer built on it (doc/pcvr-design.md, "The differential test"). One interpreter runs the
//! flat CFG, its SSA form and the optimized SSA on the same random inputs; the traces of events
//! (each obligation or effect with the values it depends on) must agree.
use std::collections::BTreeMap;

use crate::bb::{preds, Func, Guard, E, S, T, V};
use crate::ir::Opk;
use crate::ops::mask;

/// a run stops after this many `Env` steps (one per instruction), at the same point in each stage
const STEPS: u64 = 2_000;
/// and after this many statements, a backstop
const STMTS: u64 = 5_000_000;
/// `Env` and calls write one byte in this window (so that their memory effect shows in fingerprints)
const ENV_BASE: u64 = 0x100_dead_0000;

// ---- pseudo-random functions (splitmix64) ----

fn mix(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}
fn h(xs: &[u64]) -> u64 {
    xs.iter().fold(0x1234_5678, |a, &x| mix(a ^ x))
}
fn hs(s: &str) -> u64 {
    h(&s.bytes().map(u64::from).collect::<Vec<_>>())
}

// ---- operations: transcribed from ops.rs (the Dafny text), not shared with opt::eval ----

fn sext(i: u64, o: u64, a: u64) -> u64 {
    if a & (1u64 << (8 * i - 1)) != 0 {
        ((a & mask(i)) | !mask(i)) & mask(o)
    } else {
        a & mask(i) & mask(o)
    }
}

/// the value of an operation (division by zero, a Dafny well-formedness failure, gives 0)
pub fn op(k: Opk, a: &[u64]) -> u64 {
    let (x, y) = (a[0], a.get(1).copied().unwrap_or(0));
    let b = |c: bool| c as u64;
    match k {
        Opk::Trunc(s) => x & mask(s),
        Opk::Bin(o, s) => {
            let r = match o {
                "+" => x.wrapping_add(y),
                "-" => x.wrapping_sub(y),
                "*" => x.wrapping_mul(y),
                "&" => x & y,
                "|" => x | y,
                "^" => x ^ y,
                "<<" => x.checked_shl(y as u32).filter(|_| y < 64).unwrap_or(0),
                ">>" => x.checked_shr(y as u32).filter(|_| y < 64).unwrap_or(0),
                _ => panic!("interp: binary op {o}"),
            };
            r & mask(s)
        }
        Opk::Div(s) => (x & mask(s)).checked_div(y & mask(s)).unwrap_or(0),
        Opk::Negate(s) => !x & mask(s),
        Opk::LzCount(s) => ((x & mask(s)).leading_zeros() as u64) - (64 - 8 * s),
        Opk::TwoComp(s) => 0u64.wrapping_sub(x) & mask(s),
        Opk::Cmp(o, s) => {
            let (p, q) = (x & mask(s), y & mask(s));
            b(match o {
                "==" => p == q,
                "!=" => p != q,
                "<" => p < q,
                _ => panic!("interp: comparison {o}"),
            })
        }
        Opk::SLess(s) => b((sext(s, 8, x) ^ (1 << 63)) < (sext(s, 8, y) ^ (1 << 63))),
        Opk::Carry(s) => {
            if s == 8 {
                b(x.wrapping_add(y) < x)
            } else {
                b(((x & mask(s)) + (y & mask(s))) >> (8 * s) != 0)
            }
        }
        Opk::Shift(o, s) => {
            if y >= 8 * s {
                0
            } else if o == "<<" {
                ((x & mask(s)) << y) & mask(s)
            } else {
                ((x & mask(s)) >> y) & mask(s)
            }
        }
        Opk::SRight(s) => {
            let v = sext(s, 8, x);
            let neg = v >> 63 == 1;
            let r = if y >= 64 {
                if neg { u64::MAX } else { 0 }
            } else if neg {
                !((!v) >> y)
            } else {
                v >> y
            };
            r & mask(s)
        }
        Opk::ZExt(i, o) => x & mask(i.min(o)),
        Opk::SExt(i, o) => sext(i, o, x),
        Opk::SubPiece(i, c, o) => ((x & mask(i)) >> (8 * c)) & mask(o),
        Opk::BoolNegate => (x ^ 1) & 0xff,
        Opk::BoolBin(o) => (if o == "&" { x & y } else { x | y }) & 0xff,
        Opk::RegRd(sh, sz) => (x >> sh) & mask(sz),
        Opk::RegWr(rsz, sh, sz) => {
            let keep = mask(rsz) & !(((mask(sz) as u128) << sh) as u64);
            (x & keep) | ((y & mask(sz)) << sh)
        }
    }
}

/// platform/Hv.dfy
fn real_addr(ea: u64) -> u64 {
    if ea >> 63 == 1 {
        ea & 0x3ff_ffff_ffff
    } else {
        (ea & 0x3ff_ffff_ffff) | 0x100_0000_0000
    }
}

// ---- memory: persistent states as a chain of writes over a seeded base ----

struct Node {
    parent: Option<usize>,
    /// the base memory under this chain (a fresh epoch: Env replaced memory as a whole)
    epoch: u64,
    writes: Vec<(u64, u8)>,
    /// XOR of h(address, byte) over the bytes that differ from the base: equal contents, equal fp
    fp: u64,
}

struct Mem {
    seed: u64,
    /// the routine's constants: a dictionary of values for the base memory
    dict: Vec<u64>,
    nodes: Vec<Node>,
    /// the contents of node `head`, materialized (loads nearly always read the newest state)
    head: usize,
    flat: BTreeMap<u64, u8>,
}

impl Mem {
    /// One aligned 8-byte group in four holds a constant of the routine repeated at width 2, 4 or
    /// 8 (a fuzzer's dictionary: loads compared with constants, table entries); elsewhere half the
    /// bytes are zero (loops waiting for a zero word, a free lock, end) and half random.
    fn base(&self, epoch: u64, a: u64) -> u8 {
        let g = h(&[self.seed, 0x67726f7570, epoch, a & !7]);
        if g % 4 == 0 && !self.dict.is_empty() {
            let c = self.dict[((g >> 2) % self.dict.len() as u64) as usize];
            let w = [2u64, 4, 8][((g >> 32) % 3) as usize];
            let i = a % w;
            return (c >> (8 * (w - 1 - i))) as u8;
        }
        let r = h(&[self.seed, 0x6d656d, epoch, a]);
        if r & 1 == 0 { 0 } else { (r >> 8) as u8 }
    }
    fn byte(&self, mut n: usize, a: u64) -> u8 {
        let e = self.nodes[n].epoch;
        loop {
            if n == self.head {
                return self.flat.get(&a).copied().unwrap_or_else(|| self.base(e, a));
            }
            let nd = &self.nodes[n];
            if let Some(&(_, v)) = nd.writes.iter().rev().find(|w| w.0 == a) {
                return v;
            }
            match nd.parent {
                Some(p) => n = p,
                None => return self.base(e, a),
            }
        }
    }
    /// a fresh memory (all of it havocked)
    fn fresh(&mut self, epoch: u64) -> usize {
        let id = self.nodes.len();
        self.nodes.push(Node { parent: None, epoch, writes: vec![], fp: h(&[0x65706f6368, epoch]) });
        self.head = id;
        self.flat.clear();
        id
    }
    /// big-endian, as lib/Pcode.dfy
    fn load(&self, n: usize, a: u64, sz: u64) -> u64 {
        (0..sz).fold(0, |v, i| (v << 8) | self.byte(n, a.wrapping_add(i)) as u64)
    }
    fn write(&mut self, n: usize, ws: Vec<(u64, u8)>) -> usize {
        let (mut fp, e) = (self.nodes[n].fp, self.nodes[n].epoch);
        let mut seen: BTreeMap<u64, u8> = BTreeMap::new();
        for &(a, v) in &ws {
            let old = seen.get(&a).copied().unwrap_or_else(|| self.byte(n, a));
            let b = self.base(e, a);
            if old != b {
                fp ^= h(&[a, old as u64]);
            }
            if v != b {
                fp ^= h(&[a, v as u64]);
            }
            seen.insert(a, v);
        }
        let id = self.nodes.len();
        if n == self.head {
            for &(a, v) in &ws {
                self.flat.insert(a, v);
            }
            self.head = id;
        }
        self.nodes.push(Node { parent: Some(n), epoch: e, writes: ws, fp });
        id
    }
    fn store(&mut self, n: usize, a: u64, sz: u64, v: u64) -> usize {
        let ws = (0..sz).map(|i| (a.wrapping_add(i), (v >> (8 * (sz - 1 - i))) as u8)).collect();
        self.write(n, ws)
    }
}

// ---- events ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ev {
    /// a store, dcbzl or slot-store guarantee: pc, kind, address (or slot), size, value, own
    Guard(u64, &'static str, u64, u64, u64, u64),
    /// an assertion or nonzero check, with its truth: the only events the optimizer may drop (if true)
    Check(String, bool),
    /// a hint or invariant: its text and the values of its variables
    Spec(String, Vec<(String, u64)>),
    /// an environment step: own, the memory's fingerprint
    Env(u64, u64),
    /// a call: the callee, its operands
    Call(String, Vec<u64>),
    Unmodelled(u64),
    Ret(Vec<(String, u64)>),
}

/// the inputs of one run
pub struct Input {
    pub seed: u64,
    /// the routine's constants, for entry values near them
    pub consts: Vec<u64>,
    /// the constants compared with: the memory dictionary (with the run's entry values of `regs`)
    pub dict: Vec<u64>,
    pub regs: Vec<String>,
    /// each callee's parameters as registers (from the flat stage, where nothing is renamed)
    pub callee_params: BTreeMap<String, Vec<V>>,
    pub own: u64,
}

impl Input {
    pub fn new(seed: u64, consts: Vec<u64>, dict: Vec<u64>, regs: Vec<String>, callee_params: BTreeMap<String, Vec<V>>) -> Input {
        Input { seed, consts, dict, regs, callee_params, own: h(&[seed, hs("own")]) & 0xffff }
    }
    /// a register's entry value: a random word, a small number, or a constant of the routine plus
    /// or minus a small number, masked to the register's width (the requires state the widths).
    /// Half the random words and offsets are aligned, as pointers are (so that their loads meet the
    /// memory's dictionary, which is laid out in aligned groups).
    fn reg(&self, r: &str, width: &dyn Fn(&V) -> u64) -> u64 {
        let z = h(&[self.seed, hs(r)]);
        let small = (z >> 8) % 33;
        let aligned = (z >> 40) & 1 == 1;
        let v = match z % 4 {
            0 | 1 if aligned => mix(z) & !0xf,
            0 | 1 => mix(z),
            2 => small,
            _ if self.consts.is_empty() => small,
            _ => {
                let off = if aligned { (small * 8).wrapping_sub(128) } else { small.wrapping_sub(16) };
                self.consts[((z >> 16) % self.consts.len() as u64) as usize].wrapping_add(off)
            }
        };
        v & width(&V::Reg(r.to_string()))
    }
}

pub struct Run {
    pub trace: Vec<Ev>,
    /// stopped by the step bound (not returned)
    pub cut: bool,
    /// the blocks entered
    pub seen: Vec<bool>,
}

struct M<'a, X> {
    f: &'a Func<X>,
    base: &'a dyn Fn(&X) -> &V,
    width: &'a dyn Fn(&V) -> u64,
    inp: &'a Input,
    vals: BTreeMap<X, u64>,
    mem: Mem,
    trace: Vec<Ev>,
    k: u64,
}

impl<X: Clone + Ord + std::fmt::Debug> M<'_, X> {
    fn is_mem(&self, x: &X) -> bool {
        matches!((self.base)(x), V::Mem)
    }
    /// a φ operand may be undefined (a variable set on only some paths into a join, its φ dead):
    /// a fixed poison value; a statement's read of an undefined variable is a translator error
    fn phi_get(&self, x: &X) -> u64 {
        match (self.base)(x) {
            V::Tmp(_) | V::Slot(_) | V::OwnNext if !self.vals.contains_key(x) => h(&[0x706f69736f6e]),
            _ => self.get(x),
        }
    }
    fn get(&self, x: &X) -> u64 {
        if let Some(&v) = self.vals.get(x) {
            return v;
        }
        // an entry value: a variable read before it is set
        match (self.base)(x) {
            V::Reg(r) | V::Entry(r) => self.inp.reg(r, self.width),
            V::Own => self.inp.own,
            V::Mem => 0,
            v => panic!("interp: {v:?} read before it is set"),
        }
    }
    /// a value as observed in a trace: memory by its contents
    fn obs(&self, x: &X) -> u64 {
        let v = self.get(x);
        if self.is_mem(x) { self.mem.nodes[v as usize].fp } else { v }
    }
    fn e(&self, e: &E<X>) -> u64 {
        match e {
            E::Var(x) => self.get(x),
            E::Const(c) => *c,
            E::Op(k, a) => op(*k, &a.iter().map(|x| self.e(x)).collect::<Vec<_>>()),
            E::Fun("RealAddr", a) => real_addr(self.e(&a[0])),
            E::Fun("Load", a) => self.mem.load(self.e(&a[0]) as usize, self.e(&a[1]), self.e(&a[2])),
            E::Fun("OwnNext", a) => {
                let mut xs = vec![self.inp.seed, hs("OwnNext")];
                xs.extend(a.iter().map(|x| self.e(x)));
                h(&xs) & 0xffff
            }
            E::Fun(f, _) => panic!("interp: function {f}"),
        }
    }
    /// not masked to the variable's width: Dafny's assignment does not mask either, and the
    /// optimizer's width assumptions are among the things tested
    fn set(&mut self, x: &X, v: u64) {
        self.vals.insert(x.clone(), v);
    }
    /// a havoc of memory: one step in eight a fresh memory (so that loops waiting on memory end),
    /// otherwise one byte written at a pseudo-random place in a window
    fn havoc(&mut self, mem: u64, salt: &[u64]) -> u64 {
        let r = h(salt);
        if r % 8 == 0 {
            return self.mem.fresh(r) as u64;
        }
        self.mem.write(mem as usize, vec![(ENV_BASE + ((r >> 3) % 64), (r >> 16) as u8)]) as u64
    }
    fn spec(&self, text: String, xs: &[(String, X)]) -> Ev {
        Ev::Spec(text, xs.iter().map(|(n, x)| (n.clone(), self.obs(x))).collect())
    }

    fn stmt(&mut self, s: &S<X>) {
        match s {
            S::Comment(_) | S::Split | S::Noop(_) => {}
            S::Set(x, e) => {
                let v = self.e(e);
                self.set(x, v)
            }
            S::Load { dst, n, ea, mem } => {
                let v = self.mem.load(self.get(mem) as usize, real_addr(self.e(ea)), *n);
                self.set(dst, v)
            }
            S::Store { pc, n, ea, v, guard, own, mem, out } => {
                let (a, v) = (real_addr(self.e(ea)), self.e(v) & mask(*n));
                let kind = match guard {
                    Guard::Plain => "store",
                    Guard::Frame => "store in frame",
                };
                self.trace.push(Ev::Guard(*pc, kind, a, *n, v, self.get(own)));
                let m = self.mem.store(self.get(mem) as usize, a, *n, v) as u64;
                self.set(out, m)
            }
            S::Zero { pc, ea, own, mem, out } => {
                let line = real_addr(self.e(ea) & !127);
                self.trace.push(Ev::Guard(*pc, "dcbzl", line, 128, 0, self.get(own)));
                let m = self.mem.write(self.get(mem) as usize, (0..128).map(|i| (line.wrapping_add(i), 0)).collect()) as u64;
                self.set(out, m)
            }
            S::FrameGuard { pc, n, kk, own } => self.trace.push(Ev::Guard(*pc, "slot", *kk as u64, *n, 0, self.get(own))),
            S::Assert(e, why) => {
                let ok = self.e(e) != 0;
                self.trace.push(Ev::Check(why.to_string(), ok))
            }
            S::In(e, _, ws) => {
                let ok = ws.contains(&self.e(e));
                self.trace.push(Ev::Check("the call goes to a table target".into(), ok))
            }
            S::NonZero(e, z) => {
                let ok = self.e(e) & mask(*z) != 0;
                self.trace.push(Ev::Check(format!("nonzero {z}"), ok))
            }
            S::Call { name, ret, params, outs, .. } => {
                let mut args: Vec<u64> = vec![self.obs(ret)];
                args.extend(params.iter().map(|p| self.obs(p)));
                self.trace.push(Ev::Call(name.clone(), args.clone()));
                self.k += 1;
                let mem_in = params.iter().find(|p| self.is_mem(p)).map(|p| self.get(p)).unwrap_or(0);
                for (i, o) in outs.iter().enumerate() {
                    let mut salt = vec![self.inp.seed, hs(name), self.k, i as u64];
                    salt.extend(&args);
                    // a register both passed and returned is unchanged half the time (as callees
                    // mostly leave registers), else a fresh value
                    // (by position: the optimizer may rename an operand to a copy of another register)
                    let same = self.inp.callee_params.get(name)
                        .and_then(|ps| ps.iter().position(|p| p == (self.base)(o)))
                        .map(|i| &params[i])
                        .filter(|_| h(&salt) & 1 == 0);
                    let v = if self.is_mem(o) {
                        self.havoc(mem_in, &salt)
                    } else if let Some(p) = same {
                        self.get(p)
                    } else {
                        h(&salt)
                    };
                    self.set(o, v)
                }
            }
            S::Env { own, mem, out } => {
                let (o, fp) = (self.get(own), self.obs(mem));
                self.trace.push(Ev::Env(o, fp));
                self.k += 1;
                let m = self.havoc(self.get(mem), &[self.inp.seed, hs("Env"), self.k, o, fp]);
                self.set(out, m)
            }
            S::Hint(t, xs) => {
                let ev = self.spec(t.clone(), xs);
                self.trace.push(ev)
            }
            S::Inv(ts, xs) => {
                let ev = self.spec(ts.join(" && "), xs);
                self.trace.push(ev)
            }
            S::Unmodelled(i) => self.trace.push(Ev::Unmodelled(*i)),
        }
    }

    fn run(mut self) -> Run {
        let preds = preds(self.f);
        let (mut b, mut from): (usize, Option<usize>) = (0, None);
        let mut stmts = 0u64;
        let mut seen = vec![false; self.f.blocks.len()];
        loop {
            seen[b] = true;
            let blk = &self.f.blocks[b];
            if let Some(p) = from {
                // φs read their operands at once, on the edge p → b
                let i = preds[b].iter().position(|&q| q == p).expect("an edge");
                let vs: Vec<u64> = blk.phis.iter().map(|(_, ops)| self.phi_get(&ops[i])).collect();
                for ((x, _), v) in blk.phis.iter().zip(vs) {
                    self.vals.insert(x.clone(), v);
                }
            }
            for s in &blk.stmts {
                self.stmt(s);
                stmts += 1;
            }
            if self.k >= STEPS || stmts >= STMTS {
                return Run { trace: self.trace, cut: true, seen };
            }
            from = Some(b);
            b = match &blk.term {
                T::Goto(t) => *t,
                T::If(c, t, e) => {
                    if self.e(c) != 0 { *t } else { *e }
                }
                T::Ret(xs) => {
                    let outs = xs.iter().map(|(v, x)| (format!("{v:?}"), self.obs(x))).collect();
                    self.trace.push(Ev::Ret(outs));
                    return Run { trace: self.trace, cut: false, seen };
                }
                T::Stop => {
                    self.trace.push(Ev::Ret(vec![("stop".into(), 0)]));
                    return Run { trace: self.trace, cut: false, seen };
                }
            };
        }
    }
}

pub fn run<X: Clone + Ord + std::fmt::Debug>(f: &Func<X>, base: &dyn Fn(&X) -> &V, width: &dyn Fn(&V) -> u64, inp: &Input) -> Run {
    // the dictionary: the constants compared with, and this run's entry values (input-to-state)
    let mut dict = inp.dict.clone();
    dict.extend(inp.regs.iter().map(|r| inp.reg(r, width)));
    let mem = Mem { seed: inp.seed, dict, nodes: vec![Node { parent: None, epoch: 0, writes: vec![], fp: 0 }], head: 0, flat: BTreeMap::new() };
    M { f, base, width, inp, vals: BTreeMap::new(), mem, trace: vec![], k: 0 }.run()
}

/// the constants of a routine, for inputs near them; with `cmp`, only the operands of comparisons
/// (the values loads are compared with: the memory dictionary)
pub fn consts<X>(f: &Func<X>, cmp: bool) -> Vec<u64> {
    let walk = |e: &E<X>, out: &mut Vec<u64>| walk_c(e, cmp, false, out);
    fn walk_c<X>(e: &E<X>, cmp: bool, under: bool, out: &mut Vec<u64>) {
        match e {
            E::Const(c) if under || !cmp => out.push(*c),
            E::Op(k, a) => {
                let u = matches!(k, Opk::Cmp(..) | Opk::SLess(_) | Opk::Carry(_));
                a.iter().for_each(|x| walk_c(x, cmp, u, out))
            }
            E::Fun(_, a) => a.iter().for_each(|x| walk_c(x, cmp, false, out)),
            _ => {}
        }
    }
    let mut out = vec![];
    for b in &f.blocks {
        for s in &b.stmts {
            match s {
                S::Set(_, e) | S::Assert(e, _) | S::In(e, ..) | S::NonZero(e, _) => walk(e, &mut out),
                S::Load { ea, .. } | S::Zero { ea, .. } => walk(ea, &mut out),
                S::Store { ea, v, .. } => {
                    walk(ea, &mut out);
                    walk(v, &mut out)
                }
                _ => {}
            }
        }
        if let T::If(c, ..) = &b.term {
            walk(c, &mut out)
        }
    }
    out.sort();
    out.dedup();
    out
}

/// each callee's parameters, as the flat stage names them
pub fn callee_params(f: &Func<V>) -> BTreeMap<String, Vec<V>> {
    let mut m = BTreeMap::new();
    for b in &f.blocks {
        for s in &b.stmts {
            if let S::Call { name, params, .. } = s {
                m.insert(name.clone(), params.clone());
            }
        }
    }
    m
}

/// the registers a routine reads or writes
pub fn regs<X: Clone>(f: &Func<X>, base: &dyn Fn(&X) -> &V) -> Vec<String> {
    let mut out = std::collections::BTreeSet::new();
    let mut add = |x: &X| {
        if let V::Reg(r) | V::Entry(r) = base(x) {
            out.insert(r.clone());
        }
    };
    for b in &f.blocks {
        for s in &b.stmts {
            if let S::Set(x, e) = s {
                add(x);
                let mut v = vec![];
                crate::bb::reads(e, &mut v);
                v.iter().for_each(&mut add);
            }
        }
    }
    out.into_iter().collect()
}

/// The pass rule: `b` is `a` with only true checks removed.
pub fn sub(a: &[Ev], b: &[Ev]) -> Result<(), String> {
    let mut j = 0;
    for (i, e) in a.iter().enumerate() {
        if j < b.len() && b[j] == *e {
            j += 1;
        } else if !matches!(e, Ev::Check(_, true)) {
            return Err(format!("event {i}: expected {e:?}, got {:?}", b.get(j)));
        }
    }
    match b.get(j) {
        None => Ok(()),
        Some(x) => Err(format!("extra event {x:?}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// opt::eval (constant folding) agrees with the interpreter's operations wherever it is defined
    #[test]
    fn eval_agrees() {
        let sizes = [1u64, 2, 4, 8];
        let mut ks: Vec<Opk> = vec![Opk::BoolNegate, Opk::BoolBin("&"), Opk::BoolBin("|")];
        for &s in &sizes {
            for o in ["+", "-", "*", "&", "|", "^"] {
                ks.push(Opk::Bin(o, s));
            }
            for o in ["==", "!=", "<"] {
                ks.push(Opk::Cmp(o, s));
            }
            for o in ["<<", ">>"] {
                ks.push(Opk::Shift(o, s));
            }
            ks.extend([Opk::Trunc(s), Opk::Div(s), Opk::Negate(s), Opk::LzCount(s), Opk::TwoComp(s), Opk::SLess(s), Opk::Carry(s), Opk::SRight(s)]);
            for &o in &sizes {
                ks.extend([Opk::ZExt(s, o), Opk::SExt(s, o)]);
                for c in 0..s {
                    if c + o <= s {
                        ks.push(Opk::SubPiece(s, c, o));
                    }
                }
            }
            for sh in [0u64, 1, 8, 31, 32, 63] {
                ks.push(Opk::RegRd(sh, s));
                if sh + 8 * s <= 64 {
                    ks.push(Opk::RegWr(8, sh, s));
                    ks.push(Opk::RegWr(4, sh, s));
                }
            }
        }
        let mut n = 0;
        for k in ks {
            for i in 0..2000u64 {
                let z = h(&[i, n]);
                let pick = |z: u64| match z % 4 {
                    0 => mix(z),
                    1 => (z >> 8) % 70,
                    2 => 1u64 << ((z >> 8) % 64),
                    _ => u64::MAX - (z >> 8) % 3,
                };
                let a = [pick(z), pick(mix(z))];
                if let Some(v) = crate::opt::eval(k, &a) {
                    assert_eq!(v, op(k, &a), "{k:?} on {a:x?}");
                }
                n += 1;
            }
        }
    }
}
