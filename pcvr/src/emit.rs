//! Dafny text for a routine, structured (doc/pcvr-design.md): flatten → SSA → opt → structure →
//! one method with `while` loops. Every SSA value is a local assigned once per execution (or
//! inlined when it is used once in an expression); a φ is a local assigned by the parallel copies
//! on the edges into its block.
use std::collections::{BTreeMap, BTreeSet};

use crate::bb::{self, Block, Func, Guard, Info, E, S, T, V};
use crate::ir::{self, Contract, Opk, Stmt as IStmt};
use crate::lift::creg;
use crate::legacy::{slot_name, Opts};
use crate::ops;
use crate::opt;
use crate::pcode::{ea_of, Program, Res};
use crate::slots::Slot;
use crate::spec::{idents, subst, Routine};
use crate::ssa::{self, SV};
use crate::structure::{self, Code};

/// Ends the assertion batch after a store's guarantee goal (StoreOK, StoreV, FrameStore,
/// RangeStore): conjoined with the store's frame and Kept goals in one batch it was unstable
/// (H1f at 0x31e58: 13-24M alone, 692M with one random seed when conjoined; design §16).
const SPLIT_GUAR: &str = "  assert {:split_here} true;";

/// The argument X of a hole's start written `RealAddr(X)`, if it is written so.
/// StackHoleOK's arithmetic on the caller's terms, as plain facts: the opaque StackHoleOK hides it,
/// and the goals after the call (a live slot's Clear) use it (0x3d's AesBlock call `0x56f4`)
fn hole_facts(x: &str, n: &str, y: &str, m: &str) -> String {
    format!("assert ({y}) - h1 < 0x2000 && ({m}) <= 0x2000 - (({y}) - h1) && ({x}) - ({y}) <= ({m}) && ({n}) <= ({m}) - (({x}) - ({y}));  // StackHoleOK's facts")
}

/// Stack geometry decided by pcvr (doc/pcvr-design.md, Stack geometry; user, 2026-12-07): the
/// offset c of `RealAddr(BASE)`, `RealAddr(BASE - 0xc)` or `RealAddr(BASE + 0xc)` from BASE.
fn off_of(t: &str, base: &str) -> Option<i64> {
    let x = t.trim().strip_prefix("RealAddr(")?.strip_suffix(')')?.trim();
    let r = x.strip_prefix(base)?.trim();
    if r.is_empty() {
        return Some(0);
    }
    let (neg, n) = if let Some(n) = r.strip_prefix('-') { (true, n) } else { (false, r.strip_prefix('+')?) };
    let n = n.trim();
    if n.contains(|ch: char| ch.is_whitespace() || ch == '(' || ch == ')') {
        return None;
    }
    let v = crate::legacy::parse_num(n)? as i64;
    Some(if neg { -v } else { v })
}
/// r1 - h1 fixed by a requires (`r1 == h1 + 0xC`, as the handlers' contract states)
pub fn r1h1_of(reqs: &[String]) -> Option<i64> {
    reqs.iter().find_map(|q| {
        let i = q.find("r1 == h1 + ")?;
        if i > 0 && q[..i].chars().last().is_some_and(|ch| ch.is_alphanumeric() || ch == '_') {
            return None;
        }
        let t: String = q[i + "r1 == h1 + ".len()..].chars().take_while(|ch| ch.is_ascii_hexdigit() || *ch == 'x' || *ch == '_').collect();
        crate::legacy::parse_num(&t).map(|v| v as i64)
    })
}
/// [a, a + n) inside [lo, lo + len), as integers
fn iv_in(a: i64, n: u64, lo: i64, len: u64) -> bool {
    a >= lo && (a as i128) + (n as i128) <= (lo as i128) + (len as i128)
}
/// [a, a + n) and [b, b + m) disjoint, as integers
fn iv_apart(a: i64, n: u64, b: i64, m: u64) -> bool {
    (a as i128) + (n as i128) <= b as i128 || (b as i128) + (m as i128) <= a as i128
}

fn real_arg(t: &str) -> Option<&str> {
    let x = t.trim().strip_prefix("RealAddr(")?.strip_suffix(')')?;
    // the parentheses balance inside: the outer pair is RealAddr's own
    let mut d = 0i32;
    for ch in x.chars() {
        d += match ch { '(' => 1, ')' => -1, _ => 0 };
        if d < 0 { return None; }
    }
    (d == 0).then_some(x)
}

fn name(x: &SV) -> String {
    let (v, k) = x;
    match v {
        V::Reg(r) if *k == 0 && r == "ret" => "ret".into(),
        V::Reg(r) => format!("{r}_{k}"),
        V::Tmp(t) => format!("u{t:x}_{k}"),
        V::Slot(s) => format!("{}_{k}", slot_name(*s)),
        V::Own => format!("own_{k}"),
        V::OwnNext => format!("on_{k}"),
        V::Mem => format!("mem_{k}"),
        V::Entry(r) => format!("{r}_0"),
    }
}

fn ty(v: &V) -> &'static str {
    match v {
        V::Own | V::OwnNext => "bv16",
        V::Mem => "Mem",
        _ => "bv64",
    }
}

struct R<'a> {
    inl: &'a BTreeMap<SV, E<SV>>,
}

impl R<'_> {
    fn e(&self, e: &E<SV>) -> String {
        match e {
            E::Var(x) => match self.inl.get(x) {
                Some(d) => self.e(d),
                None => name(x),
            },
            E::Const(c) => ops::konst(*c),
            E::Fun("Load", a) => match &a[2] {
                E::Const(n) => format!("Load({}, {}, {n})", self.e(&a[0]), self.e(&a[1])),
                _ => unreachable!(),
            },
            E::Fun(n, a) => format!("{n}({})", a.iter().map(|x| self.e(x)).collect::<Vec<_>>().join(", ")),
            // a full-width shift by a constant: ops::shr_k / shl_k (no shift-amount goals)
            E::Op(Opk::Bin(o @ (">>" | "<<"), 8), a) if matches!(a[1], E::Const(c) if c < 64) => {
                let E::Const(c) = a[1] else { unreachable!() };
                if *o == ">>" { ops::shr_k(&self.e(&a[0]), c) } else { ops::shl_k(&self.e(&a[0]), c) }
            }
            E::Op(Opk::Bin("+", 8), a) if matches!(a[1], E::Const(c) if c >= 1 << 63) => {
                let E::Const(c) = a[1] else { unreachable!() };
                format!("({} - {})", self.e(&a[0]), ops::konst(0u64.wrapping_sub(c)))
            }
            E::Op(k, a) => {
                // a constant operand: a plain literal where the other operand types it (a binary
                // op, a full-width compare); inside the masking templates `(c as bv64)`, which a
                // bare literal would leave an int (ops::konst)
                let typed = |i: usize| {
                    let partner = a.len() == 2 && !matches!(a[1 - i], E::Const(_));
                    partner && (matches!(k, Opk::Bin(..)) || matches!(k, Opk::Cmp(_, s) if *s >= 8))
                };
                let a: Vec<String> = a
                    .iter()
                    .enumerate()
                    .map(|(i, x)| match x {
                        // typed by a let: `(c as bv64)` is a range-check goal, the let none (probe/letk.dfy)
                        E::Const(c) if !typed(i) => format!("(var c_: bv64 := 0x{c:x}; c_)"),
                        _ => self.e(x),
                    })
                    .collect();
                match *k {
                    Opk::Trunc(s) => ops::trunc(s, &a[0]),
                    Opk::Bin(o, s) => ops::bin(o, s, &a[0], &a[1]),
                    Opk::Div(s) => ops::div(s, &a[0], &a[1]),
                    Opk::Negate(s) => ops::negate(s, &a[0]),
                    Opk::LzCount(s) => format!("LzCount({s}, {})", a[0]),
                    Opk::TwoComp(s) => ops::twocomp(s, &a[0]),
                    Opk::Cmp(o, s) => ops::cmp(o, s, &a[0], &a[1]),
                    Opk::SLess(s) => ops::sless(s, &a[0], &a[1]),
                    Opk::Carry(s) => ops::carry(s, &a[0], &a[1]),
                    Opk::Shift(o, s) => ops::shift(o, s, &a[0], &a[1]),
                    Opk::SRight(s) => ops::sright(s, &a[0], &a[1]),
                    Opk::ZExt(i, o) => ops::zext(i, o, &a[0]),
                    Opk::SExt(i, o) => ops::sext(i, o, &a[0]),
                    Opk::SubPiece(i, c, o) => ops::subpiece(i, c, o, &a[0]),
                    Opk::BoolNegate => ops::bool_negate(&a[0]),
                    Opk::BoolBin(o) => ops::bool_bin(o, &a[0], &a[1]),
                    Opk::RegRd(sh, sz) => ops::regrd(sh, sz, &a[0]),
                    Opk::RegWr(rs, sh, sz) => ops::regwr(rs, sh, sz, &a[0], &a[1]),
                }
            }
        }
    }

    /// a condition: the value is nonzero
    fn cond(&self, e: &E<SV>) -> String {
        match e {
            E::Var(x) if self.inl.contains_key(x) => self.cond(&self.inl[x]),
            E::Op(Opk::Cmp(o, 8), a) => format!("{} {o} {}", self.e(&a[0]), self.e(&a[1])),
            _ => format!("{} != 0", self.e(e)),
        }
    }
}

/// spec text with its variables renamed
fn spec_text(t: &str, xs: &[(String, SV)]) -> String {
    let m: BTreeMap<&str, String> = xs.iter().map(|(n, x)| (n.as_str(), name(x))).collect();
    subst(t, |w| m.get(w).cloned())
}

// v lies in the code of the routine: one interval per maximal run of consecutive instructions
// (4 bytes apart). A disjunction per instruction (41 for a far stub) made Z3's value propagation
// loop on the prefix copies Dafny makes of a `||` chain (H60, doc/pcvr-design.md, Measuring).
fn in_code(v: &str, s: &BTreeSet<u64>) -> String {
    let mut runs: Vec<(u64, u64)> = vec![];
    for &p in s {
        match runs.last_mut() {
            Some((lo, len)) if *lo + *len == p => *len += 4,
            _ => runs.push((p, 4)),
        }
    }
    if runs.is_empty() {
        return "false".into();
    }
    runs.iter().map(|(lo, len)| format!("{v} - 0x{lo:x} < 0x{len:x}")).collect::<Vec<_>>().join(" || ")
}

struct W<'a> {
    n: String,
    f: &'a Func<SV>,
    preds: Vec<Vec<usize>>,
    r: R<'a>,
    hl: String,
    hn: String,
    frame: String,
    writes: Option<(String, String)>,
    lifted: bool,
    /// each environment step's output memory to its input (`mem_pre` in a hint: the memory before
    /// the step that made the hint's `mem`)
    env_in: BTreeMap<String, String>,
    /// it calls a `stackargs` contract (frame stores then state the value they store)
    stackargs: bool,
    /// the routine is verified with `isolate_assertions`
    isolate: bool,
    /// the lifted slots and their sizes (a callee's hole must miss each one live after the call)
    slot_n: BTreeMap<i64, u64>,
    /// r1 at each call, as entry r1 + k, by instruction address (the stack analysis)
    r1_at: BTreeMap<u64, i64>,
    /// the instruction being rendered (its `// @0x..` comment)
    pc: u64,
    /// the routine's hole start as entry r1 + c (from `RealAddr(r1_0 ± c)`, or `RealAddr(h1 + a)`
    /// with r1 - h1 fixed by the requires)
    hole_off: Option<i64>,
    /// loads rendered as an arbitrary value (`havoc`), by image offset
    havoc: Vec<u64>,
    /// value-checked stores (`vstore`), by image offset
    vstores: Vec<u64>,
    /// an interrupt vector: KeptV, EnvV (doc/pcvr-design.md, Interrupt vectors)
    vector: bool,
    contracts: &'a BTreeMap<String, Contract>,
    /// the invariant conjuncts of each loop header
    invs: BTreeMap<usize, Vec<String>>,
    /// the postcondition's conjuncts, asserted at each return
    posts: Vec<String>,
    // posts[..nframe]: the frame (MemPost, masks, unchanged registers); the rest the spec's
    nframe: usize,
    /// the block being rendered is a loop header (its Inv statements are the loop's invariants)
    at_header: bool,
    /// `keep` cells (doc/pcvr-design.md §15)
    keeps: Vec<KeepE>,
    /// the block whose code is being rendered as a method (0: the routine's; else a cut's)
    root: usize,
    /// cut points (§20): block -> (its method, its parameters, the facts its precondition adds)
    cuts: BTreeMap<usize, (String, Vec<SV>, Vec<String>)>,
    /// the method's own parameters, as a call passes them on ("h1, ret, X_0, ..., own_0, mem_0")
    base_args: String,
    /// the method's outputs ("X, ..., own, mem"), which a cut's call assigns
    outs_d: String,
    out: Vec<String>,
}

/// a `keep` cell: [r1_0 - k, + sz) keeps the value it has in `kp{i}` in the blocks `AT`'s block
/// dominates, after the hint `kp{i} := mem;` there
struct KeepE {
    i: usize,
    k: u64,
    sz: u64,
    /// the instruction (image offset) from which the fact is no longer carried: in its block from
    /// it on, and in every block reachable from that block (`after`)
    to: u64,
    after: BTreeSet<usize>,
    blk: usize,
    dom: BTreeSet<usize>,
    active: bool,
}

impl KeepE {
    fn a(&self) -> String {
        format!("r1_0 - 0x{:x}", self.k)
    }
    /// the fact carried across a step: the lemma call, from the step's input to its output memory
    fn env(&self, m: &str, out: &str) -> String {
        format!("KeepEnv(h1, r1_0, 0x{k:x}, {a}, {z}, {z}, kp{i}, {m}, {out});", k = self.k, a = self.a(), z = self.sz, i = self.i)
    }
    fn call(&self, holes: &[(&str, &str)], m: &str, out: &str) -> String {
        let hs: Vec<String> = holes.iter().map(|(l, n)| format!("{l}, {n}")).collect();
        let nm = if holes.len() == 2 { "KeepCall2" } else { "KeepCall" };
        format!("{nm}(h1, r1_0, 0x{k:x}, {a}, {z}, {z}, {}, kp{i}, {m}, {out});", hs.join(", "), k = self.k, a = self.a(), z = self.sz, i = self.i)
    }
    fn store(&self, m: &str, n: u64) -> String {
        format!("KeepStore({m}, ra, {n}, v, {a}, {z}, kp{i});", a = self.a(), z = self.sz, i = self.i)
    }
    fn zero(&self, m: &str) -> String {
        format!("KeepZero({m}, line, {a}, {z}, {z}, kp{i});", a = self.a(), z = self.sz, i = self.i)
    }
    fn inv(&self, m: &str) -> String {
        format!("Load({m}, RealAddr({a}), {z}) == Load(kp{i}, RealAddr({a}), {z})", a = self.a(), z = self.sz, i = self.i)
    }
}

impl W<'_> {
    /// a hint's text: `mem_pre` is the memory before the environment step that made its `mem` (a
    /// fact carried across that step; any other use fails to verify, it is only a name)
    fn hint_text(&self, t: &str, xs: &[(String, SV)]) -> String {
        let cur = xs.iter().find(|x| x.0 == "mem").map(|x| name(&x.1));
        let pre = cur.and_then(|m| self.env_in.get(&m).cloned()).unwrap_or_else(|| "mem_pre_not_after_an_env_step".into());
        let t = subst(t, |w| if w == "mem_pre" { Some(pre.clone()) } else { None });
        format!("{}  // hint", spec_text(&t, xs))
    }
    fn line(&mut self, ind: usize, s: String) {
        // isolated (`isolate_assertions`): every assertion is its own query already, so the split
        // points are only trivial queries of their own (H41: 507 of 3630 goals; §21)
        let s = if self.isolate && s.contains("assert {:split_here} true;") {
            let k: Vec<&str> = s.lines().filter(|x| x.trim() != "assert {:split_here} true;").collect();
            if k.is_empty() {
                return;
            }
            k.join("\n")
        } else {
            s
        };
        self.out.push(format!("{}{s}", "  ".repeat(ind)));
    }

    fn stmt(&mut self, s: &S<SV>, pc: u64, ind: usize) {
        let (hl, hn, nn) = (self.hl.clone(), self.hn.clone(), self.n.clone());
        let e = |w: &Self, x: &E<SV>| w.r.e(x);
        match s {
            S::Comment(c) => {
                if let Some(x) = c.strip_prefix("@0x").and_then(|t| t.split(':').next()).and_then(|t| u64::from_str_radix(t, 16).ok()) {
                    self.pc = x;
                }
                self.line(ind, format!("// {c}"))
            }
            S::Split => self.line(ind, "assert {:split_here} true;".into()),
            S::Set(x, v) => {
                if !self.r.inl.contains_key(x) {
                    let l = format!("{} := {};", name(x), e(self, v));
                    self.line(ind, l)
                }
            }
            S::Load { dst, .. } if self.havoc.contains(&(pc & 0xffff_ffff)) => {
                // an arbitrary value: covers whatever the load reads, so no frame check (A16)
                let l = format!("{} := *;  // havoc: the load's value is left arbitrary", name(dst));
                self.line(ind, l)
            }
            S::Load { dst, n, ea, mem } => {
                let out = if self.lifted { format!(" assert {nn}_Out(la, {n}, r1_0);") } else { String::new() };
                let l = format!("{{ var la := RealAddr({});{out} {} := Load({}, la, {n}); }}", e(self, ea), name(dst), name(mem));
                self.line(ind, l)
            }
            S::Store { pc, n, ea, v, own, mem, out, .. } if self.vstores.contains(&(pc & 0xffff_ffff)) => {
                // a store to a cell of J, JR or JS: its value keeps the invariant (StoreV, SPEC §4)
                let own = name(own);
                let l = vec![
                    "{".to_string(),
                    format!("  var ea: bv64 := {}; var ra := RealAddr(ea); var v: bv64 := {};", e(self, ea), e(self, v)),
                    format!("  assert StoreV({own}, ra, {n}, v);  // Guar, value-checked"),
                    SPLIT_GUAR.to_string(),
                    if self.lifted { format!("  assert {nn}_Out(ra, {n}, r1_0);  // misses the frame") } else { String::new() },
                    format!("  KeptStoreV(h1, {own}, {hl}, {hn}, mem_0, {}, ra, {n}, {n}, v);", name(mem)),
                    format!("  {} := Store({}, ra, {n}, v);", name(out), name(mem)),
                    self.keeps.iter().filter(|k| k.active).map(|k| format!("  {}", k.store(&name(mem), *n))).collect::<Vec<_>>().join(" "),
                    "}".to_string(),
                ];
                for x in l.into_iter().filter(|x| !x.is_empty()) {
                    self.line(ind, x)
                }
            }
            S::Store { pc, n, ea, v, guard, own, mem, out } => {
                let own = name(own);
                let g = match (guard, &self.writes) {
                    (Guard::Frame, _) if self.vector => format!("FrameStore(h1, 0x{pc:x}, {own}, r1_0, {}, ea, {n});", self.frame),
                    // FrameStore's hole is the frame; widened to the routine's (FrameIn at entry)
                    (Guard::Frame, _) => format!(
                        "FrameStore(h1, 0x{pc:x}, {own}, r1_0, {f}, ea, {n}); StoreOKWiden(h1, 0x{pc:x}, {own}, RealAddr(r1_0 - {f}), {f}, {hl}, {hn}, ra, {n});",
                        f = self.frame
                    ),
                    (Guard::Plain, Some((d, wn))) => format!("RangeStore(h1, {d}, {wn}, ea, {n}, 0x{pc:x}, {own});"),
                    (Guard::Plain, None) => format!("assert StoreOK(h1, 0x{pc:x}, {own}, {hl}, {hn}, ra, {n}) by {{ reveal StoreOK(); }}"),
                };
                let l = vec![
                    "{".to_string(),
                    format!("  var ea: bv64 := {}; var ra := RealAddr(ea); var v: bv64 := {};", e(self, ea), e(self, v)),
                    format!("  {g}  // Guar"),
                    SPLIT_GUAR.to_string(),
                    if self.lifted { format!("  assert {nn}_Out(ra, {n}, r1_0);  // misses the frame") } else { String::new() },
                    if self.vector {
                        format!("  KeptVStore(h1, 0x{pc:x}, {own}, mem_0, {}, ra, {n}, {n}, v);", name(mem))
                    } else {
                        format!("  KeptStore(h1, 0x{pc:x}, {own}, {hl}, {hn}, mem_0, {}, ra, {n}, {n}, v);", name(mem))
                    },
                    format!("  {} := Store({}, ra, {n}, v);", name(out), name(mem)),
                    self.keeps.iter().filter(|k| k.active).map(|k| format!("  {}", k.store(&name(mem), *n))).collect::<Vec<_>>().join(" "),
                    // a routine passing stack arguments (a `stackargs` callee) reads its frame
                    // stores back in the callee's precondition: the stored value, as a fact
                    if self.stackargs && *guard == Guard::Frame && (*n == 4 || *n == 8) {
                        format!("  StoreLoad({m}, ra, {n}, v); StoreLoadFrame({m}, ra, {n}, v);", m = name(mem))
                    } else if self.stackargs && *guard == Guard::Frame {
                        // a narrower store between a stack argument's store and the call
                        format!("  StoreLoadFrame({m}, ra, {n}, v);", m = name(mem))
                    } else {
                        String::new()
                    },
                    "}".to_string(),
                ];
                for x in l.into_iter().filter(|x| !x.is_empty()) {
                    self.line(ind, x)
                }
            }
            S::Zero { pc, ea, own, mem, out } => {
                let own = name(own);
                let l = vec![
                    "{".to_string(),
                    format!("  var line := RealAddr({} & !127);", e(self, ea)),
                    match &self.writes {
                        // the line lies in the argument range [d, d + n)
                        Some((d, wn)) => format!("  RangeStore(h1, {d}, {wn}, {} & !127, 128, 0x{pc:x}, {own});  // Guar", e(self, ea)),
                        None => format!("  assert StoreOK(h1, 0x{pc:x}, {own}, {hl}, {hn}, line, 128) by {{ reveal StoreOK(); }}  // Guar"),
                    },
                    SPLIT_GUAR.to_string(),
                    if self.lifted { format!("  assert {nn}_Out(line, 128, r1_0);  // misses the frame") } else { String::new() },
                    if self.vector {
                        format!("  KeptVZero(h1, 0x{pc:x}, {own}, mem_0, {}, line, 128);", name(mem))
                    } else {
                        format!("  KeptZero(h1, 0x{pc:x}, {own}, {hl}, {hn}, mem_0, {}, line, 128);", name(mem))
                    },
                    format!("  {} := Zero({}, line, 128);", name(out), name(mem)),
                    self.keeps.iter().filter(|k| k.active).map(|k| format!("  {}", k.zero(&name(mem)))).collect::<Vec<_>>().join(" "),
                    "}".to_string(),
                ];
                for x in l.into_iter().filter(|x| !x.is_empty()) {
                    self.line(ind, x)
                }
            }
            S::FrameGuard { pc, n, kk, own } => {
                // j = F + kk: the slot's offset from the frame's bottom (in the frame: checked at translation)
                let f = crate::legacy::parse_num(&self.frame).expect("a lifted slot store has a frame") as i64;
                let l = format!("SlotStore(h1, 0x{pc:x}, {}, r1_0, {}, {:#x}, {n});  // Guar of the lifted slot store", name(own), self.frame, f + kk);
                self.line(ind, l)
            }
            S::Assert(c, why) => {
                // a lifted slot's address is the stack analysis's own result (stack.rs): decided by
                // pcvr, an assumption (user, 2026-12-07); other asserts stay goals
                let kw = if *why == "the lifted slot" { "assume {:axiom}" } else { "assert" };
                let l = format!("{kw} {};  // {why}", self.r.cond(c));
                self.line(ind, l)
            }
            S::In(x, p, _) => {
                let l = format!("assert {p}({}) by {{ reveal {p}; }}  // the call goes to a table target", self.r.e(x));
                self.line(ind, l)
            }
            S::NonZero(x, z) => {
                let l = format!("assert {} & Mask({z}) != 0;  // step defined", e(self, x));
                self.line(ind, l)
            }
            S::Call { name: cn, ret, params, outs, live } => {
                let c = &self.contracts[cn];
                let m: BTreeMap<&str, String> = c.params.iter().zip(params.iter()).map(|(p, x)| (p.as_str(), name(x))).collect();
                let h = |t: &str| subst(t, |w| m.get(w).cloned());
                let (mem_in, mem_out) = (name(params.last().unwrap()), name(outs.last().unwrap()));
                let args: Vec<String> = params.iter().map(name).collect();
                let outs: Vec<String> = outs.iter().map(name).collect();
                // Stack geometry pcvr decides (user, 2026-12-07): with r1 here = entry r1 + rk (the
                // stack analysis) and the holes at constant offsets, containment and disjointness are
                // integer facts, checked here and emitted as assumptions (sound by GeomHole,
                // GeomClear, GeomApart in lib/Lift.dfy, given HoleInStk asserted at the entry). A
                // check that fails or cannot be made leaves the goal as before.
                let routine = self.hole_off.zip(crate::legacy::parse_num(&hn));
                let rk = self.r1_at.get(&self.pc).copied();
                let iv = |lo: &str, len: &str| -> Option<(i64, u64)> {
                    let (rlo, rn) = routine?;
                    let a = rk? + off_of(lo, "r1")?;
                    let n = crate::legacy::parse_num(len)?;
                    iv_in(a, n, rlo, rn).then_some((a, n))
                };
                // a callee with no hole (0, 0) needs nothing of ours (GeomNone)
                let none1 = c.hole.0.trim() == "0" && c.hole.1.trim() == "0";
                let g1 = iv(&c.hole.0, &c.hole.1);
                let g2 = c.hole2.as_ref().filter(|_| c.stack2).and_then(|(a, b)| iv(a, b));
                let slot_ok = |k: i64| routine.is_some_and(|(rlo, rn)| iv_in(k, self.slot_n[&k], rlo, rn));
                let l = vec![
                    "{".to_string(),
                    format!("  var c_lo: bv64 := {}; var c_len: bv64 := {};", h(&c.hole.0), h(&c.hole.1)),
                    match &c.hole2 {
                        Some((a, b)) => format!("  var c_lo2: bv64 := {}; var c_len2: bv64 := {};", h(a), h(b)),
                        None => String::new(),
                    },
                    // a stack hole inside the routine's: its containment by EA arithmetic (HoleInStack)
                    // (otherwise HoleInQ: the containment as a quantified goal, as before)
                    match (real_arg(&c.hole.0).filter(|x| x.starts_with("r1")), real_arg(&hl)) {
                        _ if g1.is_some() => format!("  assume {{:axiom}} HoleIn(h1, c_lo, c_len, {hl}, {hn});  // pcvr: the callee's hole lies in ours (GeomHole)"),
                        _ if none1 => format!("  assume {{:axiom}} HoleIn(h1, c_lo, c_len, {hl}, {hn});  // pcvr: the callee has no hole (GeomNone)"),
                        (Some(x), Some(y)) => {
                            let a = format!("h1, {}, c_len, {y}, {hn}", h(x));
                            format!("  {}\n  assert StackHoleOK({a}) by {{ reveal StackHoleOK(); }} HoleInStack({a});", hole_facts(&h(x), "c_len", y, &hn))
                        }
                        _ => format!("  HoleInQ(h1, c_lo, c_len, {hl}, {hn});"),
                    },
                    // a `stack2` contract's second hole, likewise
                    match (c.hole2.as_ref().filter(|_| c.stack2).and_then(|(a, _)| real_arg(a)), real_arg(&hl)) {
                        _ if g2.is_some() => format!("  assume {{:axiom}} HoleIn(h1, c_lo2, c_len2, {hl}, {hn});  // pcvr: the callee's hole lies in ours (GeomHole)"),
                        (Some(x), Some(y)) => {
                            let a = format!("h1, {}, c_len2, {y}, {hn}", h(x));
                            format!("  {}\n  assert StackHoleOK({a}) by {{ reveal StackHoleOK(); }} HoleInStack({a});", hole_facts(&h(x), "c_len2", y, &hn))
                        }
                        _ if c.hole2.is_some() => format!("  HoleInQ(h1, c_lo2, c_len2, {hl}, {hn});"),
                        _ => String::new(),
                    },
                    // the stack arguments it reads miss the lifted slots: a fact of the call's inputs,
                    // checked before it (after it, with the callee's memory effect in context, it was
                    // heavy-tailed: FMake 0x26774 6.7-159M by seed, FLoad 0x264e0 a time-out)
                    match c.stackargs {
                        Some((k, sn)) if self.lifted => {
                            let q = format!("RealAddr(r1 + 0x{k:x})");
                            let decided = iv(&q, &format!("0x{sn:x}")).is_some_and(|(a, n)| self.slot_n.iter().all(|(&s, &m)| slot_ok(s) && iv_apart(a, n, s, m)));
                            if decided {
                                format!("  assume {{:axiom}} {nn}_Args({}, 0x{sn:x}, r1_0);  // pcvr: the stack arguments it reads are not lifted (GeomApart)", h(&q))
                            } else {
                                format!("  assert {nn}_Args({}, 0x{sn:x}, r1_0);  // the stack arguments it reads are not lifted", h(&q))
                            }
                        }
                        _ => String::new(),
                    },
                    format!("  {} := {cn}(h1, {}, {});  // by contract", outs.join(", "), name(ret), args.join(", ")),
                    // the callee's preconditions and what follows the call, apart: together their cost
                    // was heavy-tailed (0x29888's call: 28-123M by seed; 1M and 3-17M apart)
                    SPLIT_GUAR.to_string(),
                    if c.hole2.is_some() {
                        format!("  KeptCall2H(h1, {hl}, {hn}, c_lo, c_len, c_lo2, c_len2, mem_0, {mem_in}, {mem_out}); KeptStackX2(h1, c_lo, c_len, c_lo2, c_len2, {mem_in}, {mem_out});")
                    } else {
                        format!("  KeptCallH(h1, {hl}, {hn}, c_lo, c_len, mem_0, {mem_in}, {mem_out}); KeptStackX(h1, c_lo, c_len, {mem_in}, {mem_out});")
                    },
                    {
                        let holes: &[(&str, &str)] = if c.hole2.is_some() { &[("c_lo", "c_len"), ("c_lo2", "c_len2")] } else { &[("c_lo", "c_len")] };
                        self.keeps.iter().filter(|k| k.active).map(|k| format!("  {}", k.call(holes, &mem_in, &mem_out))).collect::<Vec<_>>().join("\n")
                    },
                    // the slots live after the call lie outside the callee's hole (§11: a dead one it
                    // covers is not read again before it is written)
                    if self.lifted && !live.is_empty() {
                        let holes: &[(&str, &str)] = if c.hole2.is_some() { &[("c_lo", "c_len"), ("c_lo2", "c_len2")] } else { &[("c_lo", "c_len")] };
                        let gs = [g1, if c.hole2.is_some() { g2 } else { None }];
                        let each: Vec<String> = live
                            .iter()
                            .flat_map(|k| holes.iter().enumerate().map(move |(i, (lo, len))| (k, i, lo, len)))
                            .map(|(k, i, lo, len)| {
                                let e = format!("Clear({lo}, {len}, RealAddr(r1_0 {} 0x{:x}), 0x{:x})", if *k < 0 { "-" } else { "+" }, k.unsigned_abs(), self.slot_n[k]);
                                // decided: the slot in our hole and apart from the callee's (GeomClear)
                                if (i == 0 && none1 && (1..=8).contains(&self.slot_n[k])) || gs[i].is_some_and(|(a, n)| slot_ok(*k) && iv_apart(a, n, *k, self.slot_n[k])) {
                                    format!("  assume {{:axiom}} {e};  // pcvr: a live slot lies outside the callee's hole (GeomClear)")
                                } else {
                                    // one assert each: as one conjunction, Z3 times out on frames with many
                                    // live slots (0x2d7a8: ten facts, each instant alone; doc/pcvr-design.md §11)
                                    format!("  assert {e};  // a live slot lies outside the callee's hole")
                                }
                            })
                            .collect();
                        each.join("\n")
                    } else {
                        String::new()
                    },
                    "}".to_string(),
                ];
                for x in l.into_iter().filter(|x| !x.is_empty()) {
                    self.line(ind, x)
                }
            }
            S::Env { own, mem, out } => {
                let l = if self.vector {
                    format!("{} := EnvV({m}); KeptVEnv(mem_0, {m}, {});", name(out), name(out), m = name(mem))
                } else {
                    format!("{} := Env(h1, {o}, {m}); KeptEnv(h1, {o}, {hl}, {hn}, mem_0, {m}, {});", name(out), name(out), o = name(own), m = name(mem))
                };
                let ks: String = self.keeps.iter().filter(|k| k.active).map(|k| format!(" {}", k.env(&name(mem), &name(out)))).collect();
                self.line(ind, l + &ks)
            }
            S::Hint(t, xs) => {
                // a hint whose `mem` is a φ of a block was stated on each incoming edge
                let at_join = idents(t).iter().any(|w| w == "mem_pre") && xs.iter().any(|x| x.0 == "mem" && self.f.blocks.iter().any(|b| b.phis.iter().any(|p| p.0 == x.1)));
                if !at_join {
                    let l = self.hint_text(t, xs);
                    self.line(ind, l)
                }
            }
            // at a loop header: the loop's invariants (rendered on the while); elsewhere a checked fact,
            // assumed by the basic blocks after it
            S::Inv(ts, xs) if !self.at_header => {
                for t in ts {
                    let l = format!("assert ({});  // spec fact", spec_text(t, xs));
                    self.line(ind, l)
                }
            }
            S::Inv(..) => {}
            S::Noop(i) => self.line(ind, format!("// userop {i}: no effect (A1)")),
            S::Unmodelled(i) => self.line(ind, format!("assert false;  // userop {i} is not modelled")),
        }
        let _ = pc;
    }

    fn code(&mut self, c: &Code, ind: usize) {
        match c {
            Code::Seq(v) => v.iter().for_each(|x| self.code(x, ind)),
            Code::Block(b) if *b != self.root && self.cuts.contains_key(b) => {}
            Code::Block(b) => {
                let pc = self.f.ea.get(b).copied().unwrap_or(0);
                let stmts = self.f.blocks[*b].stmts.clone();
                // a cut's invariants: in its method's precondition (§20), not checked again
                self.at_header = self.invs.contains_key(b) || (*b == self.root && *b != 0);
                for kp in self.keeps.iter_mut() {
                    kp.active = kp.dom.contains(b) && kp.blk != *b && !kp.after.contains(b);
                }
                for s in &stmts {
                    // from the instruction TO on, the fact is no longer carried
                    if let S::Comment(c) = s {
                        if let Some(a) = c.strip_prefix("@0x").and_then(|x| x.split(':').next()).and_then(|x| u64::from_str_radix(x, 16).ok()) {
                            for kp in self.keeps.iter_mut() {
                                if (a & 0xffff_ffff) >= kp.to {
                                    kp.active = false;
                                }
                            }
                        }
                    }
                    self.stmt(s, pc, ind);
                    if let S::Hint(t, _) = s {
                        for kp in self.keeps.iter_mut() {
                            if *t == format!("kp{} := mem;", kp.i) {
                                kp.active = true;
                            }
                        }
                    }
                }
            }
            Code::If(b, x, y) => {
                let T::If(cnd, ..) = &self.f.blocks[*b].term else { unreachable!() };
                let l = format!("if {} {{", self.r.cond(cnd));
                self.line(ind, l);
                self.code(x, ind + 1);
                self.line(ind, "} else {".into());
                self.code(y, ind + 1);
                self.line(ind, "}".into());
            }
            Code::Loop(b, body) => {
                // the invariants on entry: a verification condition of their own
                self.line(ind, "assert {:split_here} true;".into());
                self.line(ind, format!("label l{b}:"));
                self.line(ind, "while true".into());
                for i in self.invs.get(b).cloned().unwrap_or_default() {
                    self.line(ind + 1, format!("invariant {i}"));
                }
                self.line(ind + 1, "decreases *".into());
                self.line(ind, "{".into());
                self.code(body, ind + 1);
                self.line(ind, "}".into());
            }
            Code::Labeled(b, body) => {
                self.line(ind, format!("label b{b}: {{"));
                self.code(body, ind + 1);
                self.line(ind, "}".into());
            }
            Code::Edge(from, to) => {
                let j: Vec<usize> = (0..self.preds[*to].len()).filter(|&j| self.preds[*to][j] == *from).collect();
                let phis = &self.f.blocks[*to].phis;
                if !phis.is_empty() {
                    // an If whose two arms go to the same block: the operands agree (one edge)
                    let j = j[0];
                    let d: Vec<String> = phis.iter().map(|p| name(&p.0)).collect();
                    let a: Vec<String> = phis.iter().map(|p| self.r.e(&E::Var(p.1[j].clone()))).collect();
                    // a hint at a join whose `mem` is a φ: stated on each edge, of that edge's operand
                    // (so that `mem_pre` names the step before it on that path)
                    for st in &self.f.blocks[*to].stmts {
                        if let S::Hint(t, xs) = st {
                            if !idents(t).iter().any(|w| w == "mem_pre") {
                                continue;
                            }
                            if let Some(k) = xs.iter().find(|x| x.0 == "mem").and_then(|x| phis.iter().position(|p| p.0 == x.1)) {
                                let xs2: Vec<(String, SV)> = xs.iter().map(|x| if x.0 == "mem" { (x.0.clone(), phis[k].1[j].clone()) } else { x.clone() }).collect();
                                let l = self.hint_text(t, &xs2);
                                self.line(ind, l);
                            }
                        }
                    }
                    let l = format!("{} := {};", d.join(", "), a.join(", "));
                    self.line(ind, l);
                }
            }
            Code::Continue(b) => {
                // re-establishing the loop's invariants: a verification condition of its own
                self.line(ind, "assert {:split_here} true;".into());
                self.line(ind, format!("continue l{b};"))
            }
            Code::Break(b) => self.line(ind, format!("break b{b};")),
            Code::Ret(b) if *b != self.root && self.cuts.contains_key(b) => {
                // a cut point (§20): the code from it is a method of its own, its result ours
                let (m, ps, facts) = self.cuts[b].clone();
                let mut args: Vec<String> = ps.iter().map(|x| self.r.e(&E::Var(x.clone()))).collect();
                args.extend((0..self.keeps.len()).map(|i| format!("kp{i}")));
                // each fact a verification condition of its own (a call's preconditions are one
                // batch, which was heavy-tailed: §20); the call then has them all
                for x in &facts {
                    self.line(ind, "assert {:split_here} true;".into());
                    match x.split_once("_Ens(") {
                        Some((cn, _)) if !cn.contains(' ') => self.line(ind, format!("assert {x} by {{ reveal {cn}_Ens; }}  // the cut's precondition: the call's ensures")),
                        // isolated, the call checks each of its preconditions alone: asserting
                        // them before it too was a second query per fact (H41: 499 goals; §21)
                        _ if self.isolate => {}
                        _ => self.line(ind, format!("assert {x};  // the cut's precondition")),
                    }
                }
                self.line(ind, "assert {:split_here} true;".into());
                let l = format!("{} := {m}({}{});", self.outs_d, self.base_args, args.iter().map(|a| format!(", {a}")).collect::<String>());
                self.line(ind, l);
                self.line(ind, "return;".into());
            }
            Code::Ret(b) if matches!(self.f.blocks[*b].term, T::Stop) => {
                // the panic: out of scope (SPEC §1); the path never returns, so it owes nothing
                self.line(ind, "while true decreases * {}  // stops: the panic (SPEC §1)".into());
            }
            Code::Ret(b) => {
                let T::Ret(xs) = &self.f.blocks[*b].term else { unreachable!() };
                let d: Vec<String> = xs.iter().map(|(v, _)| match v {
                    V::Reg(r) => r.clone(),
                    V::Own => "own".into(),
                    V::Mem => "mem".into(),
                    _ => unreachable!(),
                }).collect();
                let a: Vec<String> = xs.iter().map(|(_, x)| self.r.e(&E::Var(x.clone()))).collect();
                let l = format!("{} := {};", d.join(", "), a.join(", "));
                self.line(ind, l);
                // the postcondition on this path: a verification condition of its own
                self.line(ind, "assert {:split_here} true;".into());
                // and each of the spec's postconditions one more: conjoined with the frame's, their
                // cost was heavy-tailed (0x1f's exit, 0xb188: 11-159M by seed; at most 38M apart)
                for (i, p) in self.posts.clone().into_iter().enumerate() {
                    if i >= self.nframe {
                        self.line(ind, "assert {:split_here} true;".into());
                    }
                    self.line(ind, format!("assert {p};  // postcondition"));
                }
                self.line(ind, "return;".into());
            }
        }
    }
}

/// a statement's SSA operands (`us`) and the values it defines (`ds`)
fn st_vars(s: &S<SV>, us: &mut Vec<SV>, ds: &mut Vec<SV>) {
    match s {
        S::Set(x, v) => {
            bb::reads(v, us);
            ds.push(x.clone());
        }
        S::Assert(v, _) | S::In(v, ..) | S::NonZero(v, _) => bb::reads(v, us),
        S::Load { dst, ea, mem, .. } => {
            bb::reads(ea, us);
            us.push(mem.clone());
            ds.push(dst.clone());
        }
        S::Store { ea, v, own, mem, out, .. } => {
            bb::reads(ea, us);
            bb::reads(v, us);
            us.extend([own.clone(), mem.clone()]);
            ds.push(out.clone());
        }
        S::Zero { ea, own, mem, out, .. } => {
            bb::reads(ea, us);
            us.extend([own.clone(), mem.clone()]);
            ds.push(out.clone());
        }
        S::FrameGuard { own, .. } => us.push(own.clone()),
        S::Call { ret, params, outs, .. } => {
            us.push(ret.clone());
            us.extend(params.iter().cloned());
            ds.extend(outs.iter().cloned());
        }
        S::Env { own, mem, out } => {
            us.extend([own.clone(), mem.clone()]);
            ds.push(out.clone());
        }
        S::Hint(_, xs) | S::Inv(_, xs) => us.extend(xs.iter().map(|x| x.1.clone())),
        _ => {}
    }
}

/// the values an expression names, through the inlined ones
fn evars(e: &E<SV>, inl: &BTreeMap<SV, E<SV>>, out: &mut BTreeSet<SV>) {
    let mut v = vec![];
    bb::reads(e, &mut v);
    for x in v {
        match inl.get(&x) {
            Some(d) => evars(d, inl, out),
            None => {
                out.insert(x);
            }
        }
    }
}

/// an entry value: a parameter of every method of the routine
fn is_entry(x: &SV) -> bool {
    matches!(x.0, V::Entry(_)) || (x.1 == 0 && matches!(x.0, V::Reg(_) | V::Own | V::Mem))
}

/// the code of one method of a routine (§20): the blocks reachable from `root` without entering
/// another cut (`inner`), the cuts it calls (`leaves`), what it defines, what it inlines, its
/// parameters (values defined before `root`) and its precondition's facts
struct Region {
    inner: BTreeSet<usize>,
    leaves: BTreeSet<usize>,
    defs: BTreeSet<SV>,
    inl: BTreeMap<SV, E<SV>>,
    params: Vec<SV>,
    facts: Vec<String>,
}

/// uses of each SSA value: (inside expressions, as a plain variable operand)
fn uses(f: &Func<SV>) -> (BTreeMap<SV, usize>, BTreeSet<SV>) {
    let mut ex: BTreeMap<SV, usize> = BTreeMap::new();
    let mut other = BTreeSet::new();
    let in_e = |e: &E<SV>, ex: &mut BTreeMap<SV, usize>| {
        let mut v = vec![];
        bb::reads(e, &mut v);
        for x in v {
            *ex.entry(x).or_default() += 1;
        }
    };
    for b in &f.blocks {
        for (_, a) in &b.phis {
            other.extend(a.iter().cloned());
        }
        for s in &b.stmts {
            match s {
                S::Set(_, e) | S::Assert(e, _) | S::In(e, ..) | S::NonZero(e, _) => in_e(e, &mut ex),
                S::Load { ea, mem, .. } => {
                    in_e(ea, &mut ex);
                    other.insert(mem.clone());
                }
                S::Store { ea, v, own, mem, .. } => {
                    in_e(ea, &mut ex);
                    in_e(v, &mut ex);
                    other.extend([own.clone(), mem.clone()]);
                }
                S::Zero { ea, own, mem, .. } => {
                    in_e(ea, &mut ex);
                    other.extend([own.clone(), mem.clone()]);
                }
                S::FrameGuard { own, .. } => {
                    other.insert(own.clone());
                }
                S::Call { ret, params, .. } => {
                    other.insert(ret.clone());
                    other.extend(params.iter().cloned());
                }
                S::Env { own, mem, .. } => other.extend([own.clone(), mem.clone()]),
                S::Hint(_, xs) | S::Inv(_, xs) => other.extend(xs.iter().map(|x| x.1.clone())),
                _ => {}
            }
        }
        match &b.term {
            T::If(c, ..) => in_e(c, &mut ex),
            T::Ret(xs) => other.extend(xs.iter().map(|x| x.1.clone())),
            T::Goto(_) | T::Stop => {}
        }
    }
    (ex, other)
}

pub struct Stats {
    pub blocks: usize,
    pub values: usize,
    pub phis: usize,
    pub lint: Vec<String>,
    /// for the differential test: the flat CFG, its SSA form, the optimized SSA
    pub stages: (Func<V>, Func<SV>, Func<SV>),
    /// the width mask of each register (the optimizer's `vbits`)
    pub widths: BTreeMap<String, u64>,
    /// with cut points (§20): the definitions the methods share (file `{n}_P`), then each cut's
    /// method (file `{n}_c{addr}`), with the cuts it calls; the routine's text is then its method
    pub parts: Vec<(String, String, Vec<String>)>,
    /// the cuts the routine's own method calls (their files, which its file includes)
    pub head_cuts: Vec<String>,
}

pub fn gen(p: &Program, r: &Routine, cfg: &ir::Cfg, slots: &[Slot], r1_at: &BTreeMap<u64, i64>, contracts: &BTreeMap<String, Contract>, _o: &Opts) -> Res<(String, Contract, Stats)> {
    let n = &r.name;
    let lifted = !slots.is_empty();
    // the registers: read, written, mentioned (as legacy.rs)
    let (mut rd, mut wr) = (BTreeSet::new(), BTreeSet::new());
    for x in cfg.insns.values() {
        ir::vars(&x.body, &mut rd, &mut wr);
    }
    let reg = |v: &ir::Var| if let ir::Var::Reg(n) = v { Some(n.clone()) } else { None };
    let mut used: BTreeSet<String> = rd.iter().chain(wr.iter()).filter_map(reg).collect();
    let mut written: BTreeSet<String> = wr.iter().filter_map(reg).collect();
    fn calls(ss: &[IStmt], out: &mut Vec<String>) {
        for s in ss {
            match s {
                IStmt::Call(c) => out.push(c.clone()),
                IStmt::If(_, a, b) => {
                    calls(a, out);
                    calls(b, out);
                }
                _ => {}
            }
        }
    }
    for x in cfg.insns.values() {
        let mut cs = vec![];
        calls(&x.body, &mut cs);
        for c in cs {
            let c = &contracts[&c];
            used.extend(c.params.iter().cloned());
            used.extend(c.outs.iter().cloned());
            written.extend(c.outs.iter().cloned());
            if lifted && c.mentions_mem && c.stackargs.is_none() {
                return Err(format!("{n}: callee {} mentions mem in its contract: not allowed with lifted slots (A13)", c.name));
            }
        }
    }
    if cfg.insns.keys().any(|pc| [0x1bc, 0x1e8].contains(pc)) {
        used.extend(["RESERVE".to_string(), "r3".to_string()]);
    }
    // a vector under EnvV keeps KeptV; one under this thread's rely (`rely thread`) has a hole and
    // calls, and keeps memory as routines do (Kept, KeptEnv, KeptCall)
    let vmem = r.vector && !r.rely_thread;
    if r.rely_thread && !r.vector {
        return Err(format!("{n}: `rely thread` is for vectors (routines always have it)"));
    }
    if vmem && (!r.calls.is_empty() || r.hole.is_some() || r.frame.is_some() || r.writes.is_some() || lifted) {
        return Err(format!("{n}: a vector has no calls, hole, frame, writes or lifted slots (without `rely thread`)"));
    }
    if r.rely_thread && (r.frame.is_some() || r.writes.is_some() || lifted || r.hole.is_none()) {
        return Err(format!("{n}: a vector with `rely thread` needs a hole and has no frame, writes or lifted slots"));
    }
    let canon: BTreeSet<&str> = p.canon.iter().map(|c| c.2.as_str()).collect();
    let mut spec_txt: Vec<&str> = r.requires.iter().chain(r.ensures.iter()).map(|s| s.as_str()).collect();
    if let Some((a, b)) = &r.hole {
        spec_txt.extend([a.as_str(), b.as_str()]);
    }
    for l in r.loops.values() {
        spec_txt.extend(l.inv.iter().map(|s| s.as_str()));
    }
    for t in spec_txt {
        used.extend(idents(t).into_iter().filter(|w| canon.contains(w.as_str())));
    }
    used.insert("LR".into());
    // a routine that implements a contract: its parameters and outputs are the contract's
    let mut used = used;
    let mut written = written;
    if let Some(cn) = &r.implements {
        let c = contracts.get(cn).ok_or(format!("{n}: implements {cn}: no such contract (translate it first)"))?;
        let extra: Vec<&String> = used.iter().filter(|x| !c.params.contains(x)).collect();
        if !extra.is_empty() {
            return Err(format!("{n}: reads registers outside {cn}'s `reads`: {extra:?}"));
        }
        let extra: Vec<&String> = written.iter().filter(|x| !c.outs.contains(x)).collect();
        if !extra.is_empty() {
            return Err(format!("{n}: writes registers outside {cn}'s `modifies`/`saves`: {extra:?}"));
        }
        used = c.params.iter().cloned().collect();
        written = c.outs.iter().cloned().collect();
    }
    let f: Vec<String> = used.into_iter().collect();
    let written: Vec<String> = written.into_iter().collect();
    let sizes: BTreeMap<String, u64> = p.canon.iter().map(|c| (c.2.clone(), c.1)).collect();
    let mut modmask: BTreeMap<String, u64> = BTreeMap::new();
    for m in &r.modifies {
        let &(o_, s_) = p.regs.get(m).ok_or(format!("modifies: unknown register {m}"))?;
        let (cn, co, cs) = creg(p, o_, s_)?;
        *modmask.entry(cn).or_default() |= ops::mask(s_) << (8 * (co + cs - o_ - s_));
    }
    // a register's frame fact, over its value `x` and entry value `x0`
    let frame = |reg: &str, x: &str, x0: &str| -> Option<String> {
        let full = ops::mask(sizes[reg]);
        let mm = modmask.get(reg).copied().unwrap_or(0);
        if mm == full {
            None
        } else if mm == 0 {
            Some(format!("{x} == {x0}"))
        } else {
            Some(format!("({x} ^ {x0}) & 0x{:x} == 0", full & !mm))
        }
    };
    let slot_names: Vec<String> = slots.iter().map(|s| slot_name(s.0)).collect();
    for e in r.ensures.iter().chain(r.ghost.iter()) {
        if lifted && idents(e).iter().any(|w| w == "mem" || slot_names.contains(w)) {
            return Err(format!("{n}: the postcondition may not mention mem or slots with lifted slots (A13): {e}"));
        }
    }
    let fset: BTreeSet<&str> = f.iter().map(|s| s.as_str()).collect();
    // spec text at the entry (requires, hole): X → X_0
    let at_entry = |e: &str| {
        subst(e, |w| {
            if fset.contains(w) || w == "own" || w == "mem" {
                Some(format!("{w}_0"))
            } else {
                None
            }
        })
    };
    // spec text at the exit (ensures, ghost): written X → X (out-parameter), others X_0
    let wset: BTreeSet<&str> = written.iter().map(|s| s.as_str()).collect();
    let at_exit = |e: &str| subst(e, |w| if fset.contains(w) && !wset.contains(w) { Some(format!("{w}_0")) } else { None });
    let hole = r.hole.clone().unwrap_or(("0".into(), "0".into()));
    let (hl, hn) = (at_entry(&hole.0), at_entry(&hole.1));
    let r1h1 = r1h1_of(&r.requires).or_else(|| r.implements.as_ref().and_then(|cn| contracts.get(cn)).and_then(|c| c.r1h1));
    let hole_off = off_of(&hl, "r1_0").or_else(|| Some(off_of(&hl, "h1")? - r1h1?));
    // flatten
    let loops: BTreeMap<u64, Vec<String>> = r
        .loops
        .iter()
        .map(|(a, l)| {
            let mut v = l.inv.clone();
            // at a cut, own is carried by the calls' postconditions (6), not assumed unchanged
            match (&l.ghost, r.cuts.contains(a)) {
                (Some(g), _) => v.push(g.clone()),
                (None, false) => v.push("own == own_0".into()),
                (None, true) => {}
            }
            (ea_of(*a), v)
        })
        .collect();
    let snames: BTreeMap<String, i64> = slots.iter().map(|s| (slot_name(s.0), s.0)).collect();
    let names = |w: &str| -> Option<V> {
        if fset.contains(w) {
            Some(V::Reg(w.into()))
        } else if let Some(k) = snames.get(w) {
            Some(V::Slot(*k))
        } else if w == "own" {
            Some(V::Own)
        } else if w == "mem" {
            Some(V::Mem)
        } else {
            None
        }
    };
    let io = |c: &str| {
        let k = &contracts[c];
        (k.params.clone(), k.outs.clone())
    };
    let cuts_ea: BTreeSet<u64> = r.cuts.iter().map(|&a| ea_of(a)).collect();
    let info = Info { entry: cfg.entry, outs: written.clone(), slots: slots.to_vec(), callee_io: &io, hints: &r.hints, loops, cuts: cuts_ea.clone(), names: &names };
    let mut flat = bb::flatten(cfg, &info)?;
    bb::slot_liveness(&mut flat);
    let flat = ssa::rpo_renumber(&flat);
    let idom = ssa::idoms(&flat);
    ssa::check_reducible(&flat, &idom).map_err(|e| format!("{n}: {e}"))?;
    let s = ssa::build(&flat, &idom);
    let slot_n: BTreeMap<i64, u64> = slots.iter().copied().collect();
    let vbits = |x: &SV| match &x.0 {
        V::Reg(r) => sizes.get(r).map(|&s| ops::mask(s)).unwrap_or(u64::MAX),
        V::Slot(k) => ops::mask(slot_n[k]),
        V::Own | V::OwnNext => 0xffff,
        _ => u64::MAX,
    };
    let fo = opt::optimize(&s, &vbits);
    let stages = (flat.clone(), s.clone(), fo.clone());
    let frame_n = r.frame.as_deref().and_then(crate::legacy::parse_num).unwrap_or(0);
    for (i, a) in slots.iter().enumerate() {
        let (lo, hi) = (a.0, a.0 + a.1 as i64);
        if lo < -(frame_n as i64) || hi > 0 {
            return Err(format!("{}: slot {lo:#x}+{} lies outside the frame of {frame_n:#x} bytes", r.name, a.1));
        }
        for b in &slots[i + 1..] {
            if lo < b.0 + b.1 as i64 && b.0 < hi {
                return Err(format!("{}: slots {:#x} and {:#x} overlap", r.name, a.0, b.0));
            }
        }
    }
    let lint = opt::lint(&fo, &vbits, frame_n);
    // SCCP may have removed blocks: recompute the order facts on the optimized routine
    let fo = renumber(&fo);
    let idom = ssa::idoms(&fo);
    let preds = bb::preds(&fo);
    // `keep` cells: AT's block (the one with its capture hint) and the blocks it dominates
    let dominates = |a: usize, mut x: usize| loop {
        if x == a {
            break true;
        }
        if x == 0 || idom[x] == usize::MAX {
            break false;
        }
        x = idom[x];
    };
    let mut keeps: Vec<KeepE> = vec![];
    if vmem && !r.keeps.is_empty() {
        return Err(format!("{n}: `keep` is not for interrupt vectors"));
    }
    for (i, &(k, sz, at, to)) in r.keeps.iter().enumerate() {
        let cap = format!("kp{i} := mem;");
        let blk = fo
            .blocks
            .iter()
            .position(|b| b.stmts.iter().any(|st| matches!(st, S::Hint(t, _) if *t == cap)))
            .ok_or(format!("{n}: keep: no instruction at 0x{at:x} (or it is unreachable)"))?;
        let dom = (0..fo.blocks.len()).filter(|&b| dominates(blk, b)).collect();
        let mut after = BTreeSet::new();
        if to != u64::MAX {
            let tag = format!("@0x{:x}:", crate::pcode::ea_of(to));
            let tb = fo
                .blocks
                .iter()
                .position(|b| b.stmts.iter().any(|st| matches!(st, S::Comment(c) if c.starts_with(&tag))))
                .ok_or(format!("{n}: keep: no instruction at 0x{to:x}"))?;
            // the blocks after TO, up to a new capture (a keep in a loop: captured again each turn)
            let mut work = fo.blocks[tb].term.succs();
            while let Some(b) = work.pop() {
                if b != blk && after.insert(b) {
                    work.extend(fo.blocks[b].term.succs());
                }
            }
        }
        keeps.push(KeepE { i, k, sz, to, after, blk, dom, active: false });
    }
    // inlining: values used once, inside an expression
    let (ex, other) = uses(&fo);
    let mut inl: BTreeMap<SV, E<SV>> = BTreeMap::new();
    for b in &fo.blocks {
        for st in &b.stmts {
            if let S::Set(x, e) = st {
                if ex.get(x) == Some(&1) && !other.contains(x) {
                    inl.insert(x.clone(), e.clone());
                }
            }
        }
    }
    // loop invariants: per header, the φs' automatic facts and the spec's
    let saves: BTreeSet<&str> = r.saves.iter().map(|s| s.as_str()).collect();
    let mut invs: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    for (bi, b) in fo.blocks.iter().enumerate() {
        if !preds[bi].iter().any(|&p| p >= bi) {
            continue;
        }
        let mut v = vec![];
        for (d, _) in &b.phis {
            match &d.0 {
                V::Mem if vmem => v.push(format!("MemPostV(mem_0, {})", name(d))),
                V::Mem => {
                    v.push(format!("MemPost(h1, {hl}, {hn}, mem_0, {})", name(d)));
                    if r.keepst {
                        v.push(format!("TKeep(own_0, mem_0, {})", name(d)));
                    }
                    for kp in keeps.iter().filter(|kp| kp.dom.contains(&bi) && kp.blk != bi && !kp.after.contains(&bi)) {
                        v.push(kp.inv(&name(d)));
                    }
                }
                V::Reg(rg) => {
                    if sizes[rg] < 8 {
                        v.push(format!("{} & !Mask({}) == 0", name(d), sizes[rg]));
                    }
                    if wset.contains(rg.as_str()) && !saves.contains(rg.as_str()) {
                        v.extend(frame(rg, &name(d), &format!("{rg}_0")));
                    }
                }
                _ => {}
            }
        }
        for st in &b.stmts {
            if let S::Inv(ts, xs) = st {
                v.extend(ts.iter().map(|t| format!("({})", spec_text(t, xs))));
            }
        }
        invs.insert(bi, v);
    }
    // the postcondition: in the header, and asserted at each return in a VC of its own (Dafny checks
    // the ensures in the shared exit block, which Boogie puts in the split dominating every return)
    let mut posts = vec![if vmem { "MemPostV(mem_0, mem)".to_string() } else { format!("MemPost(h1, {hl}, {hn}, mem_0, mem)") }];
    for x in written.iter().filter(|x| sizes[x.as_str()] < 8) {
        posts.push(format!("{x} & !Mask({}) == 0", sizes[x.as_str()]));
    }
    for x in &written {
        if let Some(fr) = frame(x, x, &format!("{x}_0")) {
            posts.push(fr);
        }
    }
    let nframe = posts.len();
    posts.push(at_exit(r.ghost.as_deref().unwrap_or("own == own_0")));
    for e in &r.ensures {
        posts.push(at_exit(e));
    }
    // not one of r.ensures: TKeep names only the T count, never a stack slot, so a caller with
    // lifted slots may call the routine (A13)
    if r.keepst {
        posts.push("TKeep(own_0, mem_0, mem)".into());
    }
    // cut points (§20): the regions, from the last cut to the routine's entry (a region calls only
    // later cuts, whose parameters it must have)
    let mut cut_blocks: Vec<usize> = vec![];
    for &a in &r.cuts {
        let b = fo.ea.iter().find(|(_, &e)| e == ea_of(a)).map(|(&b, _)| b).ok_or(format!("{n}: cut 0x{a:x}: no block starts there"))?;
        if preds[b].iter().any(|&p| p >= b) {
            return Err(format!("{n}: cut 0x{a:x}: a loop header (use `loop`)"));
        }
        cut_blocks.push(b);
    }
    cut_blocks.sort();
    let cutset: BTreeSet<usize> = cut_blocks.iter().copied().collect();
    let mut defblk: BTreeMap<SV, usize> = BTreeMap::new();
    let mut setdef: BTreeMap<SV, E<SV>> = BTreeMap::new();
    #[allow(clippy::type_complexity)]
    let mut calldef: BTreeMap<SV, (String, SV, Vec<SV>, Vec<SV>)> = BTreeMap::new();
    for (bi, b) in fo.blocks.iter().enumerate() {
        for p in &b.phis {
            defblk.insert(p.0.clone(), bi);
        }
        for st in &b.stmts {
            let (mut us, mut ds) = (vec![], vec![]);
            st_vars(st, &mut us, &mut ds);
            for d in ds {
                defblk.insert(d, bi);
            }
            if let S::Set(x, e) = st {
                setdef.insert(x.clone(), e.clone());
            }
            if let S::Call { name: cn, ret, params, outs, .. } = st {
                for o in outs {
                    calldef.insert(o.clone(), (cn.clone(), ret.clone(), params.clone(), outs.clone()));
                }
            }
        }
    }
    let mut phidef: BTreeMap<SV, Vec<SV>> = BTreeMap::new();
    for b in &fo.blocks {
        for (x, ops) in &b.phis {
            phidef.insert(x.clone(), ops.clone());
        }
    }
    // 7: the earlier value v a value equals, through copies, calls that keep it (own: no `ghost`;
    // a register: `saves`) and φs whose operands all reach one v. A cut then carries x == v (the
    // head proves it), and v's own facts (6)
    fn root_of(v: &SV, calldef: &BTreeMap<SV, (String, SV, Vec<SV>, Vec<SV>)>, setdef: &BTreeMap<SV, E<SV>>, phidef: &BTreeMap<SV, Vec<SV>>, contracts: &BTreeMap<String, Contract>, seen: &mut BTreeSet<SV>) -> SV {
        if !seen.insert(v.clone()) {
            return v.clone();
        }
        if let Some((cn, _, ps, os)) = calldef.get(v) {
            let Some(c) = contracts.get(cn) else { return v.clone() };
            let i = os.iter().position(|o| o == v).unwrap();
            let from = if i < c.outs.len() {
                match c.params.iter().position(|p| *p == c.outs[i]) {
                    Some(j) if c.saves.contains(&c.outs[i]) => ps[j].clone(),
                    _ => return v.clone(),
                }
            } else if i == c.outs.len() && c.keeps_own {
                ps[ps.len() - 2].clone()
            } else {
                return v.clone();
            };
            return root_of(&from, calldef, setdef, phidef, contracts, seen);
        }
        if let Some(E::Var(y)) = setdef.get(v) {
            return root_of(y, calldef, setdef, phidef, contracts, seen);
        }
        if let Some(ops) = phidef.get(v) {
            let rs: BTreeSet<SV> = ops.iter().filter(|o| *o != v).map(|o| root_of(o, calldef, setdef, phidef, contracts, &mut seen.clone())).collect();
            if rs.len() == 1 {
                return rs.into_iter().next().unwrap();
            }
        }
        v.clone()
    }
    // a cut's parameters are named in its caller (the call's arguments, the facts asserted before
    // it): never inlined, to a fixpoint (inlining less only changes which values are named)
    let mut regions: BTreeMap<usize, Region>;
    loop {
    regions = BTreeMap::new();
    let rf = R { inl: &inl };
    for &root in std::iter::once(&0).chain(cut_blocks.iter()).collect::<Vec<_>>().iter().rev() {
        let root = *root;
        let (mut inner, mut leaves) = (BTreeSet::new(), BTreeSet::new());
        let mut work = vec![root];
        while let Some(b) = work.pop() {
            if b != root && cutset.contains(&b) {
                leaves.insert(b);
            } else if inner.insert(b) {
                work.extend(fo.blocks[b].term.succs());
            }
        }
        if let Some(b) = inner.iter().chain(leaves.iter()).find(|&&b| b < root) {
            return Err(format!("{n}: the cut at block {root} reaches block {b} before it: a cut inside a loop"));
        }
        let mut defs: BTreeSet<SV> = BTreeSet::new();
        let mut raw: Vec<SV> = vec![];
        for &b in &inner {
            let blk = &fo.blocks[b];
            if b != root {
                defs.extend(blk.phis.iter().map(|p| p.0.clone()));
            }
            for st in &blk.stmts {
                if b == root && root != 0 && matches!(st, S::Inv(..)) {
                    continue;
                }
                let mut ds = vec![];
                st_vars(st, &mut raw, &mut ds);
                defs.extend(ds);
            }
            match &blk.term {
                T::If(c, ..) => bb::reads(c, &mut raw),
                T::Ret(xs) => raw.extend(xs.iter().map(|x| x.1.clone())),
                _ => {}
            }
            for t in blk.term.succs() {
                for (j, &p) in preds[t].iter().enumerate() {
                    if p == b {
                        raw.extend(fo.blocks[t].phis.iter().map(|ph| ph.1[j].clone()));
                    }
                }
            }
        }
        for l in &leaves {
            defs.extend(fo.blocks[*l].phis.iter().map(|p| p.0.clone()));
            raw.extend(regions[l].params.iter().cloned());
        }
        let rinl: BTreeMap<SV, E<SV>> = inl.iter().filter(|(x, _)| defblk.get(*x).is_some_and(|b| inner.contains(b))).map(|(x, e)| (x.clone(), e.clone())).collect();
        let mut refd = BTreeSet::new();
        for x in &raw {
            evars(&E::Var(x.clone()), &rinl, &mut refd);
        }
        let mut params: BTreeSet<SV> = refd.into_iter().filter(|x| !defs.contains(x) && !is_entry(x)).collect();
        let mut facts = vec![];
        if root == 0 && !params.is_empty() {
            return Err(format!("{n}: values used but defined nowhere: {:?}", params.iter().map(name).collect::<Vec<_>>()));
        }
        if root != 0 {
            // 5: the spec's invariants at the cut (and `own == own_0`, or its ghost)
            let mut cur: BTreeMap<String, SV> = BTreeMap::new();
            for st in &fo.blocks[root].stmts {
                if let S::Inv(ts, xs) = st {
                    facts.extend(ts.iter().map(|t| format!("({})", spec_text(t, xs))));
                    params.extend(xs.iter().map(|x| x.1.clone()).filter(|x| !is_entry(x)));
                    cur.extend(xs.iter().cloned());
                }
            }
            // 2: what a loop header gets, about the state at the cut
            let m = name(&cur["mem"]);
            facts.push(if vmem { format!("MemPostV(mem_0, {m})") } else { format!("MemPost(h1, {hl}, {hn}, mem_0, {m})") });
            if r.keepst {
                facts.push(format!("TKeep(own_0, mem_0, {m})"));
            }
            for kp in keeps.iter().filter(|kp| kp.dom.contains(&root) && kp.blk != root && !kp.after.contains(&root)) {
                facts.push(kp.inv(&m));
            }
            for rg in &written {
                if let Some(x) = cur.get(rg) {
                    if !saves.contains(rg.as_str()) && !is_entry(x) {
                        facts.extend(frame(rg, &name(x), &format!("{rg}_0")));
                    }
                }
            }
            // 4: the checks passed on every path to the cut
            let mut d = root;
            while d != 0 {
                let p = idom[d];
                if let T::If(c, a, e) = &fo.blocks[p].term {
                    let only = |s: usize| preds[s].len() == 1 && dominates(s, root);
                    let f = if a == e {
                        None
                    } else if only(*a) {
                        Some(rf.cond(c))
                    } else if only(*e) {
                        Some(format!("!({})", rf.cond(c)))
                    } else {
                        None
                    };
                    if let Some(f) = f {
                        facts.push(f);
                        let mut vs = BTreeSet::new();
                        evars(c, &inl, &mut vs);
                        params.extend(vs.into_iter().filter(|x| !is_entry(x)));
                    }
                }
                d = p;
            }
            // 3: the parameters' definitions, when expressions over values before the cut
            let mut work: Vec<SV> = params.iter().cloned().collect();
            let mut seen = BTreeSet::new();
            let mut defined: BTreeSet<SV> = BTreeSet::new();
            while let Some(x) = work.pop() {
                if !seen.insert(x.clone()) {
                    continue;
                }
                // 7: a φ (here or at a join above) equal to one earlier value
                if phidef.contains_key(&x) && !matches!(x.0, V::Mem) && defblk.get(&x).is_some_and(|&b| b == root || dominates(b, root)) {
                    let v = root_of(&x, &calldef, &setdef, &phidef, contracts, &mut BTreeSet::new());
                    if v != x && (is_entry(&v) || defblk.get(&v).is_some_and(|&b| b != root && dominates(b, root))) {
                        facts.push(format!("{} == {}", name(&x), rf.e(&E::Var(v.clone()))));
                        if !is_entry(&v) {
                            params.insert(v.clone());
                            work.push(v);
                        }
                    }
                    continue;
                }
                if defblk.get(&x).is_none_or(|&b| b == root || !dominates(b, root)) {
                    continue;
                }
                // 6: a call's result: the callee's postconditions, over the call's arguments and
                // results (its own, kept transitively: a lock taken above; its mem, not: that would
                // pull in every call before the cut)
                if let Some((cn, ret, ps, os)) = calldef.get(&x) {
                    let all: Vec<String> = std::iter::once(name(ret)).chain(ps.iter().chain(os.iter()).map(|v| rf.e(&E::Var(v.clone())))).collect();
                    let f = format!("{cn}_Ens(h1, {})", all.join(", "));
                    if !facts.contains(&f) {
                        facts.push(f);
                        for v in std::iter::once(ret).chain(ps.iter()).chain(os.iter()).filter(|v| !is_entry(v)) {
                            params.insert(v.clone());
                            if !matches!(v.0, V::Mem) {
                                work.push(v.clone());
                            }
                        }
                    }
                    continue;
                }
                let Some(e) = setdef.get(&x) else { continue };
                facts.push(format!("{} == {}", name(&x), rf.e(e)));
                defined.insert(x.clone());
                let mut vs = BTreeSet::new();
                evars(e, &inl, &mut vs);
                for v in vs.into_iter().filter(|x| !is_entry(x)) {
                    params.insert(v.clone());
                    work.push(v);
                }
            }
            // masks: of every parameter narrower than 64 bits, spelled as the contracts' and the
            // loops' (`& !Mask(n)`): `& !0xff` cost 648M where this cost 8M (§20). Not for one
            // whose definition is carried (3): the mask follows from it, and the goal at the call
            // was only cost (0x36: 300 s for `sl_m2e4 & !Mask(4) == 0`, its definition `x & 0xffffffff`)
            for x in params.iter().filter(|x| !defined.contains(*x)) {
                let nb = match &x.0 {
                    V::Reg(rg) => sizes.get(rg).copied().unwrap_or(8),
                    V::Slot(k) => slot_n[k],
                    _ => 8,
                };
                if nb < 8 {
                    facts.push(format!("{} & !Mask({nb}) == 0", name(x)));
                }
            }
        }
        regions.insert(root, Region { inner, leaves, defs, inl: rinl, params: params.into_iter().collect(), facts });
    }
    let named: Vec<SV> = regions.values().flat_map(|g| g.params.iter()).filter(|x| inl.contains_key(*x)).cloned().collect();
    if named.is_empty() {
        break;
    }
    for x in named {
        inl.remove(&x);
    }
    }
    let r_ = R { inl: &inl };
    let mut w = W {
        posts: posts.clone(),
        nframe,
        n: n.clone(),
        f: &fo,
        preds: preds.clone(),
        r: r_,
        hl: hl.clone(),
        hn: hn.clone(),
        frame: r.frame.clone().unwrap_or_default(),
        writes: r.writes.as_ref().map(|(d, x)| (at_entry(d), at_entry(x))),
        lifted,
        slot_n: slots.iter().copied().collect(),
        r1_at: r1_at.clone(),
        pc: 0,
        hole_off,
        env_in: fo.blocks.iter().flat_map(|b| b.stmts.iter()).filter_map(|s| if let S::Env { mem, out, .. } = s { Some((name(out), name(mem))) } else { None }).collect(),
        isolate: r.isolate,
        stackargs: r.loadfacts || r.calls.iter().any(|c| contracts.get(c).is_some_and(|k| k.stackargs.is_some())),
        havoc: r.havoc.clone(),
        vstores: r.vstores.clone(),
        vector: vmem,
        contracts,
        invs,
        at_header: false,
        keeps,
        root: 0,
        cuts: cut_blocks.iter().map(|&b| (b, (format!("{n}_c{:x}", fo.ea[&b] & 0xffff_ffff), regions[&b].params.clone(), regions[&b].facts.clone()))).collect(),
        base_args: format!("h1, {}{}own_0, mem_0", if r.vector { "" } else { "ret, " }, f.iter().map(|x| format!("{x}_0, ")).collect::<String>()),
        outs_d: written.iter().map(|x| format!("{x}, ")).collect::<String>() + "own, mem",
        out: vec![],
    };
    let succ = |b: usize| fo.blocks[b].term.succs();
    let is_if = |b: usize| matches!(fo.blocks[b].term, T::If(..));
    // each method's code: the structure of its region, with the cuts it calls as leaves
    let mut bodies: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    for (&root, rg) in &regions {
        let inr = |b: usize| rg.inner.contains(&b);
        let rpreds: Vec<Vec<usize>> = (0..fo.blocks.len()).map(|b| if inr(b) || rg.leaves.contains(&b) { preds[b].iter().copied().filter(|&p| inr(p)).collect() } else { vec![] }).collect();
        // dominators within the region (Cooper, Harvey, Kennedy, as ssa::idoms): blocks in order
        let mut rid = vec![usize::MAX; fo.blocks.len()];
        rid[root] = root;
        let order: Vec<usize> = rg.inner.iter().chain(rg.leaves.iter()).copied().collect::<BTreeSet<_>>().into_iter().collect();
        let mut changed = true;
        while changed {
            changed = false;
            for &b in order.iter().filter(|&&b| b != root) {
                let mut new = usize::MAX;
                for &p in &rpreds[b] {
                    if rid[p] != usize::MAX {
                        new = if new == usize::MAX {
                            p
                        } else {
                            let (mut x, mut y) = (p, new);
                            while x != y {
                                while x > y {
                                    x = rid[x];
                                }
                                while y > x {
                                    y = rid[y];
                                }
                            }
                            x
                        };
                    }
                }
                if rid[b] != new {
                    rid[b] = new;
                    changed = true;
                }
            }
        }
        rid[root] = usize::MAX;
        let leaves = &rg.leaves;
        let rsucc = |b: usize| if leaves.contains(&b) { vec![] } else { succ(b) };
        let g = structure::G { succ: &rsucc, is_if: &is_if, preds: rpreds, idom: rid };
        let code = g.do_tree(root);
        w.root = root;
        w.r = R { inl: &rg.inl };
        w.code(&code, 1);
        bodies.insert(root, std::mem::take(&mut w.out));
    }
    let _ = idom;
    let body = bodies.remove(&0).unwrap();
    // the text
    let mut l: Vec<String> = vec![format!("// Generated by pcvr from {} -- do not edit.", r.file), String::new()];
    if lifted {
        // A16 over the frame [r1_0 - F, r1_0) as one interval; the slot layout is checked above, on
        // constants. With `buffer`s, over the span of the lifted slots [r1_0 - S, r1_0) only: the
        // lifting needs just the slots untouched, and the buffers below them may then be written
        let span = if r.buffers.is_empty() { frame_n } else { slots.iter().map(|a| a.0.unsigned_abs()).max().unwrap_or(frame_n) };
        let fr = format!("RealAddr(r1_0 - 0x{span:x}), 0x{span:x}");
        // with `buffer`s, an access inside the span may still miss each slot (a store-only back
        // chain between an inlined callee's saved registers and ours): the lifting needs only that
        let out = if r.buffers.is_empty() { format!("Apart(q, n, {fr})") } else { format!("Apart(q, n, {fr}) || {n}_Args(q, n, r1_0)") };
        l.push(format!("predicate {n}_Out(q: bv64, n: bv64, r1_0: bv64) {{ {out} }}"));
        l.push(format!("predicate {n}_Miss(lo: bv64, len: bv64, r1_0: bv64) {{ Clear(lo, len, {fr}) }}"));
        // each lifted slot missed: for an access in the span, and for a callee's stack arguments
        // (`stackargs`), which its `requires` reads in memory, where the lifting keeps every byte
        // but the slots'
        let each: Vec<String> = slots.iter().map(|&(k, m)| format!("Apart(q, n, RealAddr(r1_0 {} 0x{:x}), 0x{m:x})", if k < 0 { "-" } else { "+" }, k.unsigned_abs())).collect();
        l.push(format!("predicate {n}_Args(q: bv64, n: bv64, r1_0: bv64) {{ {} }}", if each.is_empty() { "true".to_string() } else { each.join(" && ") }));
        l.push(String::new());
    }
    let internal: BTreeSet<u64> = cfg.insns.keys().copied().collect();
    // tables of table calls: their words as in hv.bin (A8, obligation 7), and the lemma that a word
    // read from them is one of the words
    let mut reqs: Vec<String> = r.requires.iter().map(|e| at_entry(e)).collect();
    for (pc, tc) in &r.table_calls {
        l.extend(table_text(n, *pc, tc));
        reqs.push(format!("{n}_T{pc:x}(mem_0)"));
    }
    let own_internal = if r.implements.is_some() { None } else { Some(&internal) };
    let mut h = header(n, false, r.vector, &f, &written, &sizes, own_internal, &reqs, &posts);
    if r.isolate {
        h[0] = h[0].replacen("method ", "method {:isolate_assertions} ", 1);
    }
    l.push(ens_pred(n, r.vector, &f, &written, &posts));
    let pre_end = l.len();
    l.extend(h);
    l.push("{".into());
    for i in 0..r.keeps.len() {
        l.push(format!("  ghost var kp{i}: Mem := mem_0;  // keep (doc/pcvr-design.md §15)"));
    }
    // Mask: the simplifier relies on the mask facts; RangeOK: a `writes` callee's precondition,
    // a disjunction of the opaque RangeFree and RangeOwnedE (each revealed where needed)
    let mut rev: Vec<String> = vec![if vmem { "MemPostV" } else { "MemPost" }.into(), "Mask".into(), "RangeOK".into()];
    if lifted {
        rev.extend([format!("{n}_Out"), format!("{n}_Miss"), format!("{n}_Args"), "Apart".into(), "Clear".into(), "FrameOK".into()]);
        if r.implements.is_some() {
            rev.push("FrameIn".into());
        }
    }
    rev.extend(r.reveal.iter().cloned());
    l.push(format!("  hide *; reveal {};", rev.join(", ")));
    // declarations: every value assigned in the body
    let mut decl: BTreeSet<SV> = BTreeSet::new();
    for b in &fo.blocks {
        decl.extend(b.phis.iter().map(|p| p.0.clone()));
        for st in &b.stmts {
            match st {
                S::Set(x, _) if !inl.contains_key(x) => {
                    decl.insert(x.clone());
                }
                S::Load { dst: x, .. } | S::Store { out: x, .. } | S::Zero { out: x, .. } | S::Env { out: x, .. } => {
                    decl.insert(x.clone());
                }
                S::Call { outs, .. } => decl.extend(outs.iter().cloned()),
                _ => {}
            }
        }
    }
    // a method's declarations (the values its region defines and does not inline) and the facts
    // every method starts with
    let prelude = |rg: &Region| -> Vec<String> {
        let mut l = vec![];
        let mut by_ty: BTreeMap<&str, Vec<String>> = BTreeMap::new();
        for x in decl.iter().filter(|x| rg.defs.contains(x) && !rg.inl.contains_key(x)) {
            by_ty.entry(ty(&x.0)).or_default().push(name(x));
        }
        for (t, xs) in by_ty {
            for chunk in xs.chunks(12) {
                l.push(format!("  var {};", chunk.iter().map(|x| format!("{x}: {t}")).collect::<Vec<_>>().join(", ")));
            }
        }
        if vmem {
            l.push("  KeptVRefl(mem_0);".into());
        } else {
            l.push(format!("  KeptRefl(h1, {hl}, {hn}, mem_0);"));
        }
        // the one goal the stack geometry pcvr decides rests on: the routine's hole lies in the
        // stack (GeomHole, GeomClear, GeomApart in lib/Lift.dfy)
        if let (Some(y), Some(_), true) = (real_arg(&hl), hole_off.and(crate::legacy::parse_num(&hn)), !vmem) {
            l.push(format!("  assert HoleInStk(h1, {y}, {hn}) by {{ reveal HoleInStk; }}  // the routine's hole lies in the stack (pcvr's stack geometry rests on it)"));
        }
        if r.implements.is_some() && !r.vector {
            // the contract's header cannot name our instructions: ret is not one of them
            l.push(format!("  assert !({});  // returns leave the routine", in_code("ret", &internal)));
        }
        if lifted {
            let fx = format!("0x{frame_n:x}");
            l.push(format!("  assert FrameOK(h1, r1_0, {fx});  // the frame: on our stack (A16)"));
            if r.implements.is_some() {
                l.push(format!("  assert FrameIn(r1_0, {fx}, {hl}, {hn});  // the frame lies in the contract's hole (A16)"));
            }
        }
        l
    };
    l.extend(prelude(&regions[&0]));
    l.extend(body);
    l.push("}".into());
    // the cuts' methods (§20): the routine's header, with the values from before the cut as
    // parameters and what crosses the cut as preconditions
    let rev_line = l.iter().find(|x| x.starts_with("  hide *; reveal ")).cloned().unwrap_or_default();
    let mut cut_files: Vec<(String, Vec<String>, Vec<String>)> = vec![];
    for (&b, (m, ps, _)) in &w.cuts {
        let rg = &regions[&b];
        let mut l: Vec<String> = vec![l[0].clone(), String::new()];
        l.push(format!("// the code from 0x{:x} (cut point, doc/pcvr-design.md §20)", fo.ea[&b] & 0xffff_ffff));
        let mut rq = reqs.clone();
        // the keeps' snapshots are the parameters kp{i}_in (kp{i} is assigned in the body)
        let nk = r.keeps.len();
        rq.extend(rg.facts.iter().map(|t| subst(t, |w| w.strip_prefix("kp").and_then(|i| i.parse::<usize>().ok()).filter(|&i| i < nk).map(|_| format!("{w}_in")))));
        let mut h = header(m, false, r.vector, &f, &written, &sizes, own_internal, &rq, &posts);
        let extra: String = ps.iter().map(|x| format!(", {}: {}", name(x), ty(&x.0))).chain((0..r.keeps.len()).map(|i| format!(", ghost kp{i}_in: Mem"))).collect();
        let h0 = h[0].strip_suffix(')').unwrap().to_string();
        h[0] = format!("{h0}{extra})");
        if r.isolate {
            h[0] = h[0].replacen("method ", "method {:isolate_assertions} ", 1);
        }
        l.extend(h);
        l.push("{".into());
        for i in 0..r.keeps.len() {
            l.push(format!("  ghost var kp{i}: Mem := kp{i}_in;  // keep (doc/pcvr-design.md §15)"));
        }
        let ens: Vec<String> = rg.facts.iter().filter_map(|x| x.split_once("_Ens(").map(|p| p.0)).filter(|cn| !cn.contains(' ')).map(|cn| format!("{cn}_Ens")).collect::<BTreeSet<_>>().into_iter().collect();
        l.push(rev_line.clone());
        if !ens.is_empty() {
            l.push(format!("  reveal {};  // the calls' ensures the cut carries (6)", ens.join(", ")));
        }
        l.extend(prelude(rg));
        l.extend(bodies.remove(&b).unwrap());
        l.push("}".into());
        cut_files.push((m.clone(), l, rg.leaves.iter().map(|lb| w.cuts[lb].0.clone()).collect()));
    }
    let mentions_mem = r.requires.iter().chain(r.ensures.iter()).chain(r.ghost.iter()).any(|e| mentions_mem(e, &r.tables));
    let contract = Contract {
        r1h1: crate::emit::r1h1_of(&r.requires),
        keeps_own: r.ghost.is_none(),
        name: n.clone(),
        entry: cfg.entry,
        params: f.clone(),
        outs: written.clone(),
        saves: r.saves.clone(),
        hole: r.hole.clone().unwrap_or(("0".into(), "0".into())),
        hole2: None,
        mentions_mem,
        stackargs: None,
        stack2: false,
    };
    let widths = sizes.iter().map(|(r, &s)| (r.clone(), ops::mask(s))).collect();
    let stats = Stats { blocks: fo.blocks.len(), values: decl.len() + inl.len(), phis: fo.blocks.iter().map(|b| b.phis.len()).sum(), lint, stages, widths, parts: vec![], head_cuts: vec![] };
    let lz = |t: String| {
        if t.contains("LzCount(") {
            // hidden by `hide *` like every function: its definition is needed where it is used
            t.replacen("hide *; reveal ", "hide *; reveal LzCount, Clz64, ClzStep, ", 1)
        } else {
            t
        }
    };
    let mut stats = stats;
    let text = if cut_files.is_empty() {
        lz(l.join("\n") + "\n")
    } else {
        let head_calls: Vec<String> = regions[&0].leaves.iter().map(|lb| w.cuts[lb].0.clone()).collect();
        stats.parts.push((format!("{n}_P"), l[..pre_end].join("\n") + "\n", vec![]));
        for (m, cl, calls) in cut_files {
            stats.parts.push((m, lz(cl.join("\n") + "\n"), calls));
        }
        let mut head = vec![l[0].clone(), String::new()];
        head.extend(l[pre_end..].iter().cloned());
        stats.head_cuts = head_calls;
        lz(head.join("\n") + "\n")
    };
    Ok((text, contract, stats))
}

/// reverse-postorder renumbering for a routine in SSA (blocks may have been dropped)
fn renumber(f: &Func<SV>) -> Func<SV> {
    // the same DFS as ssa::rpo_renumber; φ operand order follows `preds`, which is recomputed from
    // the new numbering, so the operands are permuted to match
    let n = f.blocks.len();
    let old_preds = bb::preds(f);
    let mut seen = vec![false; n];
    let mut post = vec![];
    let mut stack = vec![(0usize, 0usize)];
    seen[0] = true;
    while let Some(&mut (b, ref mut i)) = stack.last_mut() {
        let succ = f.blocks[b].term.succs();
        if *i < succ.len() {
            let s = succ[*i];
            *i += 1;
            if !seen[s] {
                seen[s] = true;
                stack.push((s, 0));
            }
        } else {
            post.push(b);
            stack.pop();
        }
    }
    post.reverse();
    let new: BTreeMap<usize, usize> = post.iter().enumerate().map(|(i, &b)| (b, i)).collect();
    let mut blocks: Vec<Block<SV>> = post
        .iter()
        .map(|&b| {
            let mut x = f.blocks[b].clone();
            x.term = match x.term {
                T::Goto(t) => T::Goto(new[&t]),
                T::If(c, a, e) => T::If(c, new[&a], new[&e]),
                r => r,
            };
            x
        })
        .collect();
    let g = Func { blocks: blocks.clone(), ea: BTreeMap::new() };
    let new_preds = bb::preds(&g);
    for (nb, &ob) in post.iter().enumerate() {
        // operand for new predecessor q (old number post[q]): its index in the old preds list,
        // counting duplicates in order
        let mut used = vec![false; old_preds[ob].len()];
        let perm: Vec<usize> = new_preds[nb]
            .iter()
            .map(|&q| {
                let j = (0..old_preds[ob].len()).find(|&j| !used[j] && old_preds[ob][j] == post[q]).unwrap();
                used[j] = true;
                j
            })
            .collect();
        for p in &mut blocks[nb].phis {
            p.1 = perm.iter().map(|&j| p.1[j].clone()).collect();
        }
    }
    let ea = f.ea.iter().filter_map(|(b, a)| new.get(b).map(|nb| (*nb, *a))).collect();
    Func { blocks, ea }
}

/// whether a contract's expression reads memory other than through one of its `table` predicates
/// or `BootFacts`: those read only stable or boot cells (their Kept lemmas need that), which lifted
/// stack slots never are, so `T(mem)` means the same with lifted slots (A13 forbids the rest)
fn mentions_mem(e: &str, tables: &[crate::spec::TableCall]) -> bool {
    let mut e = e.replace("BootFacts(mem)", "");
    for t in tables {
        e = e.replace(&format!("{}(mem)", t.contract), "");
    }
    idents(&e).iter().any(|w| w == "mem")
}

/// a method's postconditions as one predicate over a call's arguments and results: a cut after a
/// call carries them (§21; the caller proves it from the call's ensures)
fn ens_pred(n: &str, vector: bool, f: &[String], written: &[String], posts: &[String]) -> String {
    let retp = if vector { "" } else { "ret: bv64, " };
    format!(
        "ghost predicate {n}_Ens(h1: bv64, {retp}{}, own_0: bv16, mem_0: Mem, {}own: bv16, mem: Mem) {{ {} }}",
        f.iter().map(|x| format!("{x}_0: bv64")).collect::<Vec<_>>().join(", "),
        written.iter().map(|x| format!("{x}: bv64, ")).collect::<String>(),
        if posts.is_empty() { "true".to_string() } else { posts.iter().map(|p| format!("({p})")).collect::<Vec<_>>().join(" && ") }
    )
}

/// a routine's header: parameters (the registers' entry values), outputs, requires, ensures.
/// Routines and contracts share it, so a routine that implements a contract has its header.
#[allow(clippy::too_many_arguments)]
fn header(n: &str, axiom: bool, vector: bool, f: &[String], written: &[String], sizes: &BTreeMap<String, u64>, internal: Option<&BTreeSet<u64>>, reqs: &[String], posts: &[String]) -> Vec<String> {
    let mut l = vec![];
    let retp = if vector { "" } else { "ret: bv64, " };
    let ax = if axiom { "{:axiom} " } else { "" };
    l.push(format!("method {ax}{n}(h1: bv64, {retp}{}, own_0: bv16, mem_0: Mem)", f.iter().map(|x| format!("{x}_0: bv64")).collect::<Vec<_>>().join(", ")));
    l.push(format!("  returns ({}own: bv16, mem: Mem)", written.iter().map(|x| format!("{x}: bv64, ")).collect::<String>()));
    l.push("  requires ValidH1(h1) && J(mem_0) && JR(mem_0) && JS(mem_0) && JT(mem_0)".into());
    if vector {
        // no locks held at the interrupt: StoreOK with no hole is then FreeStore (the vector's guarantee)
        l.push("  requires own_0 == 0".into());
    } else {
        if let Some(i) = internal {
            l.push(format!("  requires !({})", in_code("ret", i)));
        }
        l.push("  requires LR_0 == ret".into());
    }
    for x in f.iter().filter(|x| sizes[x.as_str()] < 8) {
        l.push(format!("  requires {x}_0 & !Mask({}) == 0", sizes[x.as_str()]));
    }
    for e in reqs {
        l.push(format!("  requires {e}"));
    }
    for p in posts {
        l.push(format!("  ensures {p}"));
    }
    l.push("  decreases *".into());
    l
}

/// the table of a table call: `{n}_T{pc}(m)`, its words as loads from m, and the lemma that a word
/// read from it, in memory that kept it (Kept), is one of them
fn table_text(n: &str, pc: u64, tc: &crate::spec::TableCall) -> Vec<String> {
    let ra = |i: u64| crate::ops::konst(((tc.base + 4 * i) & 0x3ff_ffff_ffff) | 0x100_0000_0000);
    let mut l = vec![format!("// the table of the call at 0x{pc:x}: {} words at EA 0x{:x}, as in hv.bin (A8, obligation 7)", tc.count, tc.base)];
    let conj: Vec<String> = (0..tc.count).map(|i| format!("Load(m, {}, 4) == 0x{:x}", ra(i), tc.words[i as usize])).collect();
    l.push(format!("opaque ghost predicate {n}_T{pc:x}(m: Mem) {{"));
    for c in conj.chunks(4) {
        l.push(format!("  {} &&", c.join(" && ")));
    }
    l.push("  true".into());
    l.push("}".into());
    let mut ws: Vec<u64> = tc.words.clone();
    ws.sort();
    ws.dedup();
    // the words as a predicate: hidden (`hide *`) except in this lemma and at the call's check, so
    // that every other condition sees an atom, not a disjunction of 118 cases (which made unrelated
    // store guards 5x as costly, doc/pcvr-design.md)
    let disj = ws.iter().map(|w| format!("t == 0x{w:x}")).collect::<Vec<_>>().join(" || ");
    l.push(format!("predicate {n}_T{pc:x}In(t: bv64) {{ {disj} }}"));
    l.push(format!("lemma {{:isolate_assertions}} {n}_T{pc:x}At(h1: bv64, lo: bv64, len: bv64, m0: Mem, m: Mem, ea: bv64)"));
    l.push(format!("  requires {n}_T{pc:x}(m0) && Kept(h1, lo, len, m0, m) && ea - 0x{:x} < 0x{:x} && ea & 3 == 0", tc.base, 4 * tc.count));
    l.push(format!("  ensures {n}_T{pc:x}In(Load(m, RealAddr(ea), 4))"));
    l.push("{".into());
    l.push(format!("  reveal Kept(); reveal {n}_T{pc:x}();"));
    let arms: Vec<String> = (0..tc.count).map(|i| format!("if ea == 0x{:x} {{}}", tc.base + 4 * i)).collect();
    l.push(format!("  {} else {{}}", arms.join(" else ")));
    l.push("}".into());
    l.push(String::new());
    l
}

/// a data table of the image (`table NAME BASE COUNT`): NAME(m), its words as loads from m, as in
/// hv.bin (A8, obligation 7); and NAMEKept: memory that kept m0 (Kept) keeps them. That lemma is
/// proven only if the words are Stable.
pub fn data_table(t: &crate::spec::TableCall) -> Vec<String> {
    let n = &t.contract;
    let mut l = vec![format!("// the data table {n}: {} words at EA 0x{:x}, as in hv.bin (A8, obligation 7)", t.count, t.base)];
    // as bytes, not words: Kept then keeps each conjunct by one instantiation. As 4-byte loads, each
    // conjunct was a bit-vector term over four bytes, and the lemma cost grew quadratically (140
    // words: over the 400M cap; as bytes: 4.9M). A caller's 4-byte load still folds to the word.
    // Plain literals: `(c as bv64)` has a range check, nested under the && chain, which timed out
    // the predicate's well-formedness check (a probe, doc/pcvr-design.md).
    let conj: Vec<String> = (0..4 * t.count)
        .map(|j| format!("Rd8(m, 0x{:x}) == 0x{:x}", ((t.base + j) & 0x3ff_ffff_ffff) | 0x100_0000_0000, (t.words[(j / 4) as usize] >> (8 * (3 - j % 4))) & 0xff))
        .collect();
    // opaque: as a plain predicate its bytes were assumed at every use of the lemma, where they
    // matched the Rd8 triggers of every Env step (one VC: 305M; opaque: 31M, doc/pcvr-design.md)
    l.push(format!("opaque ghost predicate {n}(m: Mem) {{"));
    for c in conj.chunks(4) {
        l.push(format!("  {} &&", c.join(" && ")));
    }
    l.push("  true".into());
    l.push("}".into());
    l.push(format!("lemma {n}Kept(h1: bv64, lo: bv64, len: bv64, m0: Mem, m: Mem)"));
    l.push(format!("  requires Kept(h1, lo, len, m0, m) && {n}(m0) ensures {n}(m)"));
    l.push(format!("{{ KeptKeptSB(h1, lo, len, m0, m); reveal KeptSB(); reveal {n}(); }}"));
    l.push(String::new());
    l
}

/// the Dafny text of a contract (`contract NAME`): a method without body, `{:axiom}`; and its
/// Contract for callers. Its header is built as an implementing routine's (`header`).
pub fn gen_contract(p: &Program, r: &Routine) -> Res<(String, Contract)> {
    let n = &r.name;
    let canon: BTreeSet<&str> = p.canon.iter().map(|c| c.2.as_str()).collect();
    let sizes: BTreeMap<String, u64> = p.canon.iter().map(|c| (c.2.clone(), c.1)).collect();
    let mut f: BTreeSet<String> = BTreeSet::new();
    for x in &r.reads {
        if !canon.contains(x.as_str()) {
            return Err(format!("{n}: reads: {x} is not a register"));
        }
        f.insert(x.clone());
    }
    let mut txt: Vec<&str> = r.requires.iter().chain(r.ensures.iter()).chain(r.ghost.iter()).map(|s| s.as_str()).collect();
    for (a, b) in r.hole.iter().chain(r.hole2.iter()) {
        txt.extend([a.as_str(), b.as_str()]);
    }
    for t in &txt {
        f.extend(idents(t).into_iter().filter(|w| canon.contains(w.as_str())));
    }
    f.insert("LR".into());
    let mut written: BTreeSet<String> = BTreeSet::new();
    let mut modmask: BTreeMap<String, u64> = BTreeMap::new();
    for (m, is_mod) in r.modifies.iter().map(|m| (m, true)).chain(r.saves.iter().map(|m| (m, false))) {
        let &(o_, s_) = p.regs.get(m).ok_or(format!("{n}: unknown register {m}"))?;
        let (cn, co, cs) = creg(p, o_, s_)?;
        if is_mod {
            *modmask.entry(cn.clone()).or_default() |= ops::mask(s_) << (8 * (co + cs - o_ - s_));
        }
        written.insert(cn);
    }
    // as a routine's: its parameters include what it writes (a partial write reads the register)
    f.extend(written.iter().cloned());
    let f: Vec<String> = f.into_iter().collect();
    let written: Vec<String> = written.into_iter().collect();
    let fset: BTreeSet<&str> = f.iter().map(|s| s.as_str()).collect();
    let wset: BTreeSet<&str> = written.iter().map(|s| s.as_str()).collect();
    let at_entry = |e: &str| subst(e, |w| if fset.contains(w) || w == "own" || w == "mem" { Some(format!("{w}_0")) } else { None });
    let at_exit = |e: &str| subst(e, |w| if fset.contains(w) && !wset.contains(w) { Some(format!("{w}_0")) } else { None });
    let hole = r.hole.clone().ok_or(format!("{n}: a contract needs a hole"))?;
    let (hl, hn) = (at_entry(&hole.0), at_entry(&hole.1));
    let mut posts = vec![match &r.hole2 {
        None => format!("MemPost(h1, {hl}, {hn}, mem_0, mem)"),
        // only an assumed contract: an implementer would need Kept2 step by step
        Some(_) if r.entry == 0 => return Err(format!("{n}: `hole2` is for assumed contracts (with an entry)")),
        Some((a, b)) => format!("MemPost2(h1, {hl}, {hn}, {}, {}, mem_0, mem)", at_entry(a), at_entry(b)),
    }];
    for x in written.iter().filter(|x| sizes[x.as_str()] < 8) {
        posts.push(format!("{x} & !Mask({}) == 0", sizes[x.as_str()]));
    }
    for x in &written {
        let full = ops::mask(sizes[x.as_str()]);
        let mm = modmask.get(x).copied().unwrap_or(0);
        if mm == 0 {
            posts.push(format!("{x} == {x}_0"));
        } else if mm != full {
            posts.push(format!("({x} ^ {x}_0) & 0x{:x} == 0", full & !mm));
        }
    }
    posts.push(at_exit(r.ghost.as_deref().unwrap_or("own == own_0")));
    for e in &r.ensures {
        posts.push(at_exit(e));
    }
    // not one of r.ensures: TKeep names only the T count, never a stack slot, so a caller with
    // lifted slots may call the routine (A13)
    if r.keepst {
        posts.push("TKeep(own_0, mem_0, mem)".into());
    }
    let reqs: Vec<String> = r.requires.iter().map(|e| at_entry(e)).collect();
    let mut l = vec![format!("// Generated by pcvr from {} -- do not edit.", r.file), if r.entry != 0 { format!("// The routine at {:#x}, by contract: ASSUMED (SPEC A11), its code not verified.", r.entry) } else { format!("// The call contract {n}: assumed here, verified by each routine that implements it.") }, String::new()];
    l.push(ens_pred(n, false, &f, &written, &posts));
    l.extend(header(n, true, false, &f, &written, &sizes, None, &reqs, &posts));
    let mentions_mem = txt.iter().any(|e| mentions_mem(e, &r.tables));
    if let Some(sa) = r.stackargs {
        stackargs_only(n, r, sa)?;
    }
    let c = Contract { keeps_own: r.ghost.is_none(), r1h1: r1h1_of(&r.requires), name: n.clone(), entry: crate::pcode::ea_of(r.entry), params: f, outs: written, saves: r.saves.clone(), hole, hole2: r.hole2.clone(), mentions_mem, stackargs: r.stackargs, stack2: r.stack2 };
    Ok((l.join("\n") + "\n", c))
}

/// `stackargs K N`: the contract mentions `mem` only in its `requires`, each time as
/// `Load(mem, RealAddr(r1 + C), W)` with [C, C + W) inside [K, K + N) (a syntactic check: the
/// argument for lifting with such a callee, doc/pcvr-design.md, needs its precondition to read
/// only those bytes)
fn stackargs_only(n: &str, r: &crate::spec::Routine, (k, sn): (u64, u64)) -> Result<(), String> {
    let hole = r.hole.clone().unwrap_or_default();
    let other = r.ensures.iter().chain(r.ghost.iter()).chain([&hole.0, &hole.1]);
    for e in other {
        if idents(e).iter().any(|w| w == "mem") {
            return Err(format!("{n}: with `stackargs`, only `requires` may mention mem"));
        }
    }
    const PRE: &str = "Load(mem, RealAddr(r1 + ";
    for e in &r.requires {
        let mut rest = e.as_str();
        let mut kept = String::new();
        while let Some(i) = rest.find(PRE) {
            kept.push_str(&rest[..i]);
            let t = &rest[i + PRE.len()..];
            let bad = || format!("{n}: `{e}`: mem only as {PRE}C), W) with constants C, W");
            let (c, t) = t.split_once("), ").ok_or_else(bad)?;
            let (w, t) = t.split_once(')').ok_or_else(bad)?;
            let c = crate::legacy::parse_num(c.trim()).ok_or_else(bad)?;
            let w = crate::legacy::parse_num(w.trim()).ok_or_else(bad)?;
            if !(k <= c && w <= sn && c - k <= sn - w) {
                return Err(format!("{n}: `{e}` reads [r1 + {c:#x}, + {w}) outside its stackargs [r1 + {k:#x}, + {sn:#x})"));
            }
            kept.push_str("0");
            rest = t;
        }
        kept.push_str(rest);
        if idents(&kept).iter().any(|w| w == "mem") {
            return Err(format!("{n}: `{e}`: mem only as {PRE}C), W)"));
        }
    }
    Ok(())
}
