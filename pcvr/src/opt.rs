//! Optimization on SSA. Trusted: each rewrite preserves the meaning of every value.
//! - a peephole simplifier: constant folding (the same operation table as `ops`), re-association of
//!   `+ const`, and possibly-set bits (the known-zero half of LLVM's computeKnownBits) to drop
//!   masks that cannot change a value; every op is normalized to 64-bit `& | ^ + << >>`;
//! - sparse conditional constant propagation (Wegman and Zadeck, 1991), iterated to its fixed point
//!   over the blocks in reverse postorder;
//! - copy propagation (and trivial φs);
//! - dead-code elimination, mark-sweep from the effects (Cytron et al. 1991, §7.1).
use std::collections::{BTreeMap, BTreeSet};

use crate::bb::*;
use crate::ir::Opk;
use crate::ops::mask;
use crate::ssa::SV;

fn sext(i: u64, o: u64, a: u64) -> u64 {
    let sign = 1u64 << (8 * i - 1);
    if a & sign != 0 {
        ((a & mask(i)) | !mask(i)) & mask(o)
    } else {
        a & mask(i) & mask(o)
    }
}

fn keep(rsz: u64, sh: u64, sz: u64) -> u64 {
    mask(rsz) & !(((mask(sz) as u128) << sh) as u64)
}

/// the value of an operation on constants (None: undefined, e.g. division by zero)
pub fn eval(k: Opk, a: &[u64]) -> Option<u64> {
    let b = |i: usize| a[i];
    Some(match k {
        Opk::Trunc(s) => b(0) & mask(s),
        Opk::Bin(op, s) => {
            let (x, y) = (b(0), b(1));
            let r = match op {
                "+" => x.wrapping_add(y),
                "-" => x.wrapping_sub(y),
                "*" => x.wrapping_mul(y),
                "&" => x & y,
                "|" => x | y,
                "^" => x ^ y,
                "<<" => if y >= 64 { 0 } else { x << y },
                ">>" => if y >= 64 { 0 } else { x >> y },
                _ => return None,
            };
            r & mask(s)
        }
        Opk::Div(s) => {
            let (x, y) = (b(0) & mask(s), b(1) & mask(s));
            if y == 0 {
                return None;
            }
            x / y
        }
        Opk::Negate(s) => !b(0) & mask(s),
        Opk::LzCount(s) => ((b(0) & mask(s)).leading_zeros() as u64) - (64 - 8 * s),
        Opk::TwoComp(s) => 0u64.wrapping_sub(b(0)) & mask(s),
        Opk::Cmp(op, s) => {
            let (x, y) = (b(0) & mask(s), b(1) & mask(s));
            (match op {
                "==" => x == y,
                "!=" => x != y,
                "<" => x < y,
                _ => return None,
            }) as u64
        }
        Opk::SLess(s) => ((sext(s, 8, b(0)) ^ (1 << 63)) < (sext(s, 8, b(1)) ^ (1 << 63))) as u64,
        Opk::Carry(s) => {
            if s == 8 {
                (b(0).wrapping_add(b(1)) < b(0)) as u64
            } else {
                (((b(0) & mask(s)) + (b(1) & mask(s))) >> (8 * s) != 0) as u64
            }
        }
        Opk::Shift(op, s) => {
            let n = b(1);
            if n >= 8 * s {
                0
            } else if op == "<<" {
                ((b(0) & mask(s)) << n) & mask(s)
            } else {
                ((b(0) & mask(s)) >> n) & mask(s)
            }
        }
        Opk::SRight(s) => {
            let x = sext(s, 8, b(0)) as i64;
            let n = b(1);
            (if n >= 64 { if x < 0 { u64::MAX } else { 0 } } else { (x >> n) as u64 }) & mask(s)
        }
        Opk::ZExt(i, o) => b(0) & mask(i.min(o)),
        Opk::SExt(i, o) => sext(i, o, b(0)),
        Opk::SubPiece(i, c, o) => ((b(0) & mask(i)) >> (8 * c)) & mask(o),
        Opk::BoolNegate => (b(0) ^ 1) & 0xff,
        Opk::BoolBin(op) => (if op == "&" { b(0) & b(1) } else { b(0) | b(1) }) & 0xff,
        Opk::RegRd(sh, sz) => (b(0) >> sh) & mask(sz),
        Opk::RegWr(rsz, sh, sz) => (b(0) & keep(rsz, sh, sz)) | ((b(1) & mask(sz)) << sh),
    })
}

/// Facts the simplifier may use about variables.
pub struct Ctx<'a, X> {
    /// the bits a variable may have set
    pub vbits: &'a dyn Fn(&X) -> u64,
    /// a variable's definition, when it is a pure expression (for linear forms)
    pub def: &'a dyn Fn(&X) -> Option<E<X>>,
}

fn smear(x: u64) -> u64 {
    if x == 0 { 0 } else { u64::MAX >> x.leading_zeros() }
}

/// the bits an expression may have set
pub fn bits<X>(e: &E<X>, c: &Ctx<X>) -> u64 {
    let b = |i: usize, a: &[E<X>]| bits(&a[i], c);
    match e {
        E::Var(x) => (c.vbits)(x),
        E::Const(k) => *k,
        E::Fun("Load", a) => match a.get(2) {
            Some(E::Const(n)) => mask(*n),
            _ => u64::MAX,
        },
        E::Fun("OwnNext", _) => 0xffff,
        E::Fun(..) => u64::MAX,
        E::Op(k, a) => match *k {
            Opk::Trunc(s) => b(0, a) & mask(s),
            Opk::Bin(op, s) => {
                let m = mask(s);
                match op {
                    "&" => b(0, a) & b(1, a) & m,
                    "|" | "^" => (b(0, a) | b(1, a)) & m,
                    "+" => {
                        let h = smear(b(0, a) | b(1, a));
                        (if h == u64::MAX { h } else { (h << 1) | 1 }) & m
                    }
                    "<<" => match &a[1] {
                        E::Const(n) if *n < 64 => (b(0, a) << n) & m,
                        _ => m,
                    },
                    ">>" => match &a[1] {
                        E::Const(n) if *n < 64 => (b(0, a) >> n) & m,
                        _ => m,
                    },
                    _ => m,
                }
            }
            Opk::Div(s) => smear(b(0, a)) & mask(s),
            Opk::Negate(s) | Opk::TwoComp(s) | Opk::Shift(_, s) | Opk::SRight(s) => mask(s),
            Opk::LzCount(_) => 0x7f,
            Opk::Cmp(..) | Opk::SLess(_) | Opk::Carry(_) => 1,
            Opk::ZExt(i, o) => b(0, a) & mask(i.min(o)),
            Opk::SExt(_, o) => mask(o),
            Opk::SubPiece(i, cc, o) => ((b(0, a) & mask(i)) >> (8 * cc)) & mask(o),
            Opk::BoolNegate => (b(0, a) | 1) & 0xff,
            Opk::BoolBin(op) => (if op == "&" { b(0, a) & b(1, a) } else { b(0, a) | b(1, a) }) & 0xff,
            Opk::RegRd(sh, sz) => (b(0, a) >> sh) & mask(sz),
            Opk::RegWr(rsz, sh, sz) => (b(0, a) & keep(rsz, sh, sz)) | ((b(1, a) & mask(sz)) << sh),
        },
    }
}

/// `base + offset`, following pure definitions (None: not linear)
pub fn lin<X: Clone>(e: &E<X>, c: &Ctx<X>, depth: u32) -> Option<(Option<X>, u64)> {
    if depth > 64 {
        return None;
    }
    match e {
        E::Const(k) => Some((None, *k)),
        E::Var(x) => match (c.def)(x) {
            Some(d) => lin(&d, c, depth + 1).or(Some((Some(x.clone()), 0))),
            None => Some((Some(x.clone()), 0)),
        },
        E::Op(Opk::Bin("+", 8), a) => {
            let (p, i) = lin(&a[0], c, depth + 1)?;
            let (q, j) = lin(&a[1], c, depth + 1)?;
            match (p, q) {
                (Some(_), Some(_)) => None,
                (p, q) => Some((p.or(q), i.wrapping_add(j))),
            }
        }
        _ => None,
    }
}

fn op<X>(k: Opk, a: Vec<E<X>>) -> E<X> {
    E::Op(k, a)
}
fn b8<X>(o: &'static str, x: E<X>, y: E<X>) -> E<X> {
    E::Op(Opk::Bin(o, 8), vec![x, y])
}

/// x & m, simplified
fn nm<X: Clone + Eq>(x: E<X>, m: u64, c: &Ctx<X>) -> E<X> {
    if bits(&x, c) & !m == 0 {
        return x;
    }
    if m == 0 {
        return E::Const(0);
    }
    match x {
        E::Const(k) => E::Const(k & m),
        E::Op(Opk::Bin("&", 8), a) if matches!(a[1], E::Const(_)) => {
            let E::Const(k) = a[1] else { unreachable!() };
            let y = a[0].clone();
            if bits(&y, c) & !(k & m) == 0 { y } else { b8("&", y, E::Const(k & m)) }
        }
        E::Op(Opk::Bin("|", 8), a) => or(nm(a[0].clone(), m, c), nm(a[1].clone(), m, c)),
        x => b8("&", x, E::Const(m)),
    }
}

fn or<X: Clone + Eq>(x: E<X>, y: E<X>) -> E<X> {
    match (&x, &y) {
        (E::Const(0), _) => y,
        (_, E::Const(0)) => x,
        (E::Const(a), E::Const(b)) => E::Const(a | b),
        _ => b8("|", x, y),
    }
}

fn shr<X: Clone + Eq>(x: E<X>, n: u64, c: &Ctx<X>) -> E<X> {
    if n == 0 {
        return x;
    }
    if n >= 64 {
        return E::Const(0);
    }
    match x {
        E::Const(k) => E::Const(k >> n),
        E::Op(Opk::Bin("|", 8), a) => or(shr(a[0].clone(), n, c), shr(a[1].clone(), n, c)),
        E::Op(Opk::Bin("<<", 8), a) if a[1] == E::Const(n) => nm(a[0].clone(), u64::MAX >> n, c),
        x if bits(&x, c) >> n == 0 => E::Const(0),
        x => b8(">>", x, E::Const(n)),
    }
}

fn shl<X: Clone + Eq>(x: E<X>, n: u64) -> E<X> {
    match x {
        _ if n == 0 => x,
        E::Const(k) => E::Const(if n >= 64 { 0 } else { k << n }),
        x => b8("<<", x, E::Const(n)),
    }
}

fn add<X: Clone + Eq>(x: E<X>, y: E<X>) -> E<X> {
    match (x, y) {
        (E::Const(a), E::Const(b)) => E::Const(a.wrapping_add(b)),
        (x, E::Const(0)) | (E::Const(0), x) => x,
        (E::Const(k), x) | (x, E::Const(k)) => match x {
            E::Op(Opk::Bin("+", 8), a) if matches!(a[1], E::Const(_)) => {
                let E::Const(j) = a[1] else { unreachable!() };
                add(a[0].clone(), E::Const(j.wrapping_add(k)))
            }
            x => b8("+", x, E::Const(k)),
        },
        (x, y) => b8("+", x, y),
    }
}

/// simplify an expression whose arguments are already simplified
fn rule<X: Clone + Eq>(k: Opk, a: Vec<E<X>>, c: &Ctx<X>) -> E<X> {
    if a.iter().all(|x| matches!(x, E::Const(_))) {
        let v: Vec<u64> = a.iter().map(|x| if let E::Const(k) = x { *k } else { 0 }).collect();
        if let Some(r) = eval(k, &v) {
            return E::Const(r);
        }
    }
    let a0 = || a[0].clone();
    match k {
        Opk::Trunc(s) => nm(a0(), mask(s), c),
        Opk::ZExt(i, o) => nm(a0(), mask(i.min(o)), c),
        Opk::Bin(o, s) => {
            let m = mask(s);
            let (x, y) = match (o, &a[0], &a[1]) {
                ("+" | "*" | "&" | "|" | "^", E::Const(_), _) => (a[1].clone(), a[0].clone()),
                _ => (a[0].clone(), a[1].clone()),
            };
            let r = match (o, &y) {
                ("+", _) => add(x, y),
                ("-", E::Const(j)) => add(x, E::Const(0u64.wrapping_sub(*j))),
                ("-", _) if x == y => E::Const(0),
                ("&", E::Const(j)) => return nm(x, j & m, c),
                ("|" | "^", E::Const(0)) => x,
                ("*", E::Const(1)) => x,
                ("*", E::Const(0)) => E::Const(0),
                ("^", _) if x == y => E::Const(0),
                ("&" | "|", _) if x == y => x,
                ("<<", E::Const(n)) => shl(x, *n),
                (">>", E::Const(n)) => shr(x, *n, c),
                _ => b8(o, x, y),
            };
            nm(r, m, c)
        }
        Opk::Shift(o, s) => match &a[1] {
            E::Const(n) if *n >= 8 * s => E::Const(0),
            E::Const(n) => {
                let x = nm(a0(), mask(s), c);
                let r = if o == "<<" { shl(x, *n) } else { shr(x, *n, c) };
                nm(r, mask(s), c)
            }
            _ => op(k, a),
        },
        Opk::SubPiece(i, cc, o) => nm(shr(nm(a0(), mask(i), c), 8 * cc, c), mask(o), c),
        Opk::RegRd(sh, sz) => nm(shr(a0(), sh, c), mask(sz), c),
        Opk::RegWr(rsz, sh, sz) => {
            let v = shl(nm(a[1].clone(), mask(sz), c), sh);
            or(nm(a0(), keep(rsz, sh, sz), c), v)
        }
        Opk::Cmp(o, s) => {
            let (x, y) = (nm(a0(), mask(s), c), nm(a[1].clone(), mask(s), c));
            if x == y {
                return E::Const((o != "!=" && o != "<") as u64);
            }
            if s == 8 && (o == "==" || o == "!=") {
                if let (Some((p, i)), Some((q, j))) = (lin(&x, c, 0), lin(&y, c, 0)) {
                    if p == q {
                        return E::Const(((i == j) == (o == "==")) as u64);
                    }
                }
            }
            op(Opk::Cmp(o, 8), vec![x, y])
        }
        Opk::BoolNegate => {
            let x = a0();
            if bits(&x, c) & !1 == 0 {
                match x {
                    E::Op(Opk::Cmp("==", 8), v) => op(Opk::Cmp("!=", 8), v),
                    E::Op(Opk::Cmp("!=", 8), v) => op(Opk::Cmp("==", 8), v),
                    x => b8("^", x, E::Const(1)),
                }
            } else {
                op(k, a)
            }
        }
        Opk::BoolBin(o) => {
            if (bits(&a[0], c) | bits(&a[1], c)) & !0xff == 0 {
                rule(Opk::Bin(o, 8), a, c)
            } else {
                op(k, a)
            }
        }
        Opk::Negate(s) => nm(op(Opk::Negate(8), a), mask(s), c),
        Opk::TwoComp(s) => nm(op(Opk::TwoComp(8), a), mask(s), c),
        _ => op(k, a),
    }
}

pub fn simp<X: Clone + Eq>(e: &E<X>, c: &Ctx<X>) -> E<X> {
    match e {
        E::Op(k, a) => rule(*k, a.iter().map(|x| simp(x, c)).collect(), c),
        E::Fun(n, a) => E::Fun(n, a.iter().map(|x| simp(x, c)).collect()),
        x => x.clone(),
    }
}

// ---- passes over a routine in SSA ----

fn each_e(s: &S<SV>, f: &mut dyn FnMut(&E<SV>)) {
    match s {
        S::Set(_, e) | S::Assert(e, _) | S::In(e, ..) | S::NonZero(e, _) => f(e),
        S::Load { ea, .. } | S::Zero { ea, .. } => f(ea),
        S::Store { ea, v, .. } => {
            f(ea);
            f(v)
        }
        _ => {}
    }
}

fn map_s(s: &S<SV>, f: &mut dyn FnMut(&E<SV>) -> E<SV>, v: &mut dyn FnMut(&SV) -> SV) -> S<SV> {
    match s {
        S::Comment(c) => S::Comment(c.clone()),
        S::Split => S::Split,
        S::Set(x, e) => S::Set(x.clone(), f(e)),
        S::Load { dst, n, ea, mem } => S::Load { dst: dst.clone(), n: *n, ea: f(ea), mem: v(mem) },
        S::Store { pc, n, ea, v: val, guard, own, mem, out } => {
            S::Store { pc: *pc, n: *n, ea: f(ea), v: f(val), guard: *guard, own: v(own), mem: v(mem), out: out.clone() }
        }
        S::Zero { pc, ea, own, mem, out } => S::Zero { pc: *pc, ea: f(ea), own: v(own), mem: v(mem), out: out.clone() },
        S::FrameGuard { pc, n, kk, own } => S::FrameGuard { pc: *pc, n: *n, kk: *kk, own: v(own) },
        S::Assert(e, w) => S::Assert(f(e), w),
        S::In(e, p, ws) => S::In(f(e), p.clone(), ws.clone()),
        S::NonZero(e, z) => S::NonZero(f(e), *z),
        S::Call { name, ret, params, outs, live } => {
            S::Call { name: name.clone(), ret: v(ret), params: params.iter().map(|p| v(p)).collect(), outs: outs.clone(), live: live.clone() }
        }
        S::Env { own, mem, out } => S::Env { own: v(own), mem: v(mem), out: out.clone() },
        S::Hint(t, xs) => S::Hint(t.clone(), xs.iter().map(|(n, x)| (n.clone(), v(x))).collect()),
        S::Inv(t, xs) => S::Inv(t.clone(), xs.iter().map(|(n, x)| (n.clone(), v(x))).collect()),
        S::Noop(i) => S::Noop(*i),
        S::Unmodelled(i) => S::Unmodelled(*i),
    }
}

/// every variable a statement reads (besides the ones in its expressions: those via each_e)
fn var_uses(s: &S<SV>) -> Vec<SV> {
    let mut u = vec![];
    each_e(s, &mut |e| reads(e, &mut u));
    match s {
        S::Load { mem, .. } => u.push(mem.clone()),
        S::Store { own, mem, .. } | S::Zero { own, mem, .. } | S::Env { own, mem, .. } => u.extend([own.clone(), mem.clone()]),
        S::FrameGuard { own, .. } => u.push(own.clone()),
        S::Call { ret, params, .. } => {
            u.push(ret.clone());
            u.extend(params.iter().cloned());
        }
        S::Hint(_, xs) | S::Inv(_, xs) => u.extend(xs.iter().map(|x| x.1.clone())),
        _ => {}
    }
    u
}

fn term_uses(t: &T<SV>) -> Vec<SV> {
    let mut u = vec![];
    match t {
        T::If(c, ..) => reads(c, &mut u),
        T::Ret(xs) => u.extend(xs.iter().map(|x| x.1.clone())),
        T::Goto(_) | T::Stop => {}
    }
    u
}

fn pure_defs(f: &Func<SV>) -> BTreeMap<SV, E<SV>> {
    let mut d = BTreeMap::new();
    for b in &f.blocks {
        for s in &b.stmts {
            if let S::Set(x, e) = s {
                d.insert(x.clone(), e.clone());
            }
        }
    }
    d
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Lat {
    Top,
    C(u64),
    Bot,
}

fn meet(a: Lat, b: Lat) -> Lat {
    match (a, b) {
        (Lat::Top, x) | (x, Lat::Top) => x,
        (Lat::C(x), Lat::C(y)) if x == y => Lat::C(x),
        _ => Lat::Bot,
    }
}

/// SCCP: the constant values and the executable edges, then the routine rewritten with them
/// (constants substituted, branches on constants resolved, unreachable blocks and dead φ operands
/// removed). The result is renumbered by `ssa::rpo` order by the caller.
fn sccp(f: &Func<SV>, vbits: &dyn Fn(&SV) -> u64) -> Func<SV> {
    let preds = preds(f);
    let mut val: BTreeMap<SV, Lat> = BTreeMap::new();
    let get = |val: &BTreeMap<SV, Lat>, x: &SV| -> Lat {
        if x.1 == 0 {
            Lat::Bot
        } else {
            val.get(x).copied().unwrap_or(Lat::Top)
        }
    };
    let mut exec_edge: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut exec = vec![false; f.blocks.len()];
    exec[0] = true;
    let defs = pure_defs(f);
    let def = |x: &SV| defs.get(x).cloned();
    let c = Ctx { vbits, def: &def };
    loop {
        let mut changed = false;
        for (b, blk) in f.blocks.iter().enumerate() {
            if !exec[b] {
                continue;
            }
            let set = |val: &mut BTreeMap<SV, Lat>, x: &SV, l: Lat, changed: &mut bool| {
                let old = get(val, x);
                let new = meet(old, l);
                if new != old {
                    val.insert(x.clone(), new);
                    *changed = true;
                }
            };
            for (d, args) in &blk.phis {
                let mut l = Lat::Top;
                for (j, a) in args.iter().enumerate() {
                    if exec_edge.contains(&(preds[b][j], b)) {
                        l = meet(l, get(&val, a));
                    }
                }
                set(&mut val, d, l, &mut changed);
            }
            let ev = |val: &BTreeMap<SV, Lat>, e: &E<SV>| -> Lat {
                let mut top = false;
                let e2 = map_e(e, &mut |x| match get(val, x) {
                    Lat::C(k) => E::Const(k),
                    Lat::Top => {
                        top = true;
                        E::Var(x.clone())
                    }
                    Lat::Bot => E::Var(x.clone()),
                });
                match simp(&e2, &c) {
                    E::Const(k) => Lat::C(k),
                    _ if top => Lat::Top,
                    _ => Lat::Bot,
                }
            };
            for s in &blk.stmts {
                match s {
                    S::Set(x, e) => {
                        let l = ev(&val, e);
                        set(&mut val, x, l, &mut changed)
                    }
                    S::Load { dst, .. } => set(&mut val, dst, Lat::Bot, &mut changed),
                    S::Store { out, .. } | S::Zero { out, .. } | S::Env { out, .. } => set(&mut val, out, Lat::Bot, &mut changed),
                    S::Call { outs, .. } => outs.iter().for_each(|o| set(&mut val, o, Lat::Bot, &mut changed)),
                    _ => {}
                }
            }
            let succ: Vec<usize> = match &blk.term {
                T::Goto(t) => vec![*t],
                T::If(cnd, a, e) => match ev(&val, cnd) {
                    Lat::Top => vec![],
                    Lat::C(0) => vec![*e],
                    Lat::C(_) => vec![*a],
                    Lat::Bot => vec![*a, *e],
                },
                T::Ret(_) | T::Stop => vec![],
            };
            for s in succ {
                if exec_edge.insert((b, s)) {
                    changed = true;
                }
                if !exec[s] {
                    exec[s] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    // rewrite
    let konst = |x: &SV| match get(&val, x) {
        Lat::C(k) => E::Const(k),
        _ => E::Var(x.clone()),
    };
    let blocks = f
        .blocks
        .iter()
        .enumerate()
        .map(|(b, blk)| {
            if !exec[b] {
                return Block { phis: vec![], stmts: vec![], term: T::Ret(vec![]) };
            }
            let phis = blk
                .phis
                .iter()
                .map(|(d, args)| {
                    let a = args.iter().enumerate().filter(|(j, _)| exec_edge.contains(&(preds[b][*j], b))).map(|x| x.1.clone()).collect();
                    (d.clone(), a)
                })
                .collect();
            // constants are substituted into expressions; their definitions stay for the variable
            // operands (φ, calls, returns) and are removed by DCE when unused
            let stmts = blk.stmts.iter().map(|s| map_s(s, &mut |e| map_e(e, &mut |x| konst(x)), &mut |x| x.clone())).collect();
            let term = match &blk.term {
                T::If(cnd, a, e) => {
                    let ok_a = exec_edge.contains(&(b, *a));
                    let ok_e = exec_edge.contains(&(b, *e));
                    match (ok_a, ok_e) {
                        (true, false) => T::Goto(*a),
                        (false, true) => T::Goto(*e),
                        _ => T::If(map_e(cnd, &mut |x| konst(x)), *a, *e),
                    }
                }
                t => t.clone(),
            };
            Block { phis, stmts, term }
        })
        .collect();
    let g = Func { blocks, ea: f.ea.clone() };
    // unreachable blocks: drop them by renumbering in reverse postorder (they have no executable
    // predecessor, so no executable edge refers to them)
    drop_unreachable(&g, &exec)
}

fn drop_unreachable(f: &Func<SV>, exec: &[bool]) -> Func<SV> {
    let new: BTreeMap<usize, usize> = (0..f.blocks.len()).filter(|&b| exec[b]).enumerate().map(|(i, b)| (b, i)).collect();
    let fix = |t: usize| new[&t];
    let blocks = (0..f.blocks.len())
        .filter(|&b| exec[b])
        .map(|b| {
            let mut x = f.blocks[b].clone();
            x.term = match x.term {
                T::Goto(t) => T::Goto(fix(t)),
                T::If(c, a, e) => T::If(c, fix(a), fix(e)),
                r => r,
            };
            x
        })
        .collect();
    let ea = f.ea.iter().filter_map(|(b, a)| new.get(b).map(|nb| (*nb, *a))).collect();
    Func { blocks, ea }
}

/// copy propagation: x := y, and φs whose operands are all one variable (or the φ itself)
fn copies(f: &Func<SV>) -> Func<SV> {
    let mut rep: BTreeMap<SV, SV> = BTreeMap::new();
    let find = |rep: &BTreeMap<SV, SV>, x: &SV| {
        let mut x = x.clone();
        while let Some(y) = rep.get(&x) {
            x = y.clone();
        }
        x
    };
    loop {
        let mut changed = false;
        for blk in &f.blocks {
            for (d, args) in &blk.phis {
                if rep.contains_key(d) {
                    continue;
                }
                let ops: BTreeSet<SV> = args.iter().map(|a| find(&rep, a)).filter(|a| a != d).collect();
                if ops.len() == 1 {
                    rep.insert(d.clone(), ops.into_iter().next().unwrap());
                    changed = true;
                }
            }
            for s in &blk.stmts {
                if let S::Set(x, E::Var(y)) = s {
                    if !rep.contains_key(x) {
                        rep.insert(x.clone(), find(&rep, y));
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    let blocks = f
        .blocks
        .iter()
        .map(|blk| {
            let phis = blk
                .phis
                .iter()
                .filter(|(d, _)| !rep.contains_key(d))
                .map(|(d, a)| (d.clone(), a.iter().map(|x| find(&rep, x)).collect()))
                .collect();
            let stmts = blk
                .stmts
                .iter()
                .filter(|s| !matches!(s, S::Set(x, _) if rep.contains_key(x)))
                .map(|s| map_s(s, &mut |e| map_e(e, &mut |x| E::Var(find(&rep, x))), &mut |x| find(&rep, x)))
                .collect();
            let term = match &blk.term {
                T::If(c, a, e) => T::If(map_e(c, &mut |x| E::Var(find(&rep, x))), *a, *e),
                T::Ret(xs) => T::Ret(xs.iter().map(|(o, x)| (o.clone(), find(&rep, x))).collect()),
                t => t.clone(),
            };
            Block { phis, stmts, term }
        })
        .collect();
    Func { blocks, ea: f.ea.clone() }
}

/// simplify every expression; drop assertions that became true
fn simplify_all(f: &Func<SV>, vbits: &dyn Fn(&SV) -> u64) -> Func<SV> {
    let defs = pure_defs(f);
    let def = |x: &SV| defs.get(x).cloned();
    let c = Ctx { vbits, def: &def };
    let blocks = f
        .blocks
        .iter()
        .map(|blk| {
            let stmts = blk
                .stmts
                .iter()
                .map(|s| map_s(s, &mut |e| simp(e, &c), &mut |x| x.clone()))
                .filter(|s| !matches!(s, S::Assert(E::Const(k), _) if *k != 0))
                .filter(|s| !matches!(s, S::NonZero(E::Const(k), z) if k & mask(*z) != 0))
                .collect();
            // branches are resolved only by SCCP, which also fixes the φ operands
            let term = match &blk.term {
                T::If(cnd, a, e) => T::If(simp(cnd, &c), *a, *e),
                t => t.clone(),
            };
            Block { phis: blk.phis.clone(), stmts, term }
        })
        .collect();
    Func { blocks, ea: f.ea.clone() }
}

/// mark-sweep DCE: the effects are every statement but Set and Load, the branch conditions and
/// the returned values
fn dce(f: &Func<SV>) -> Func<SV> {
    let mut def: BTreeMap<SV, Vec<SV>> = BTreeMap::new();
    let mut live: BTreeSet<SV> = BTreeSet::new();
    let mut work: Vec<SV> = vec![];
    for blk in &f.blocks {
        for (d, a) in &blk.phis {
            def.insert(d.clone(), a.clone());
        }
        for s in &blk.stmts {
            match s {
                S::Set(x, _) | S::Load { dst: x, .. } => {
                    def.insert(x.clone(), var_uses(s));
                }
                _ => work.extend(var_uses(s)),
            }
        }
        work.extend(term_uses(&blk.term));
    }
    while let Some(x) = work.pop() {
        if live.insert(x.clone()) {
            if let Some(u) = def.get(&x) {
                work.extend(u.iter().cloned());
            }
        }
    }
    let blocks = f
        .blocks
        .iter()
        .map(|blk| Block {
            phis: blk.phis.iter().filter(|(d, _)| live.contains(d)).cloned().collect(),
            stmts: blk.stmts.iter().filter(|s| !matches!(s, S::Set(x, _) | S::Load { dst: x, .. } if !live.contains(x))).cloned().collect(),
            term: blk.term.clone(),
        })
        .collect();
    Func { blocks, ea: f.ea.clone() }
}

/// The pipeline: SCCP, simplification, copy propagation, simplification (with the copies
/// resolved), DCE. Blocks may become unreachable only in SCCP, which drops them.
pub fn optimize(f: &Func<SV>, vbits: &dyn Fn(&SV) -> u64) -> Func<SV> {
    let f = sccp(f, vbits);
    let f = simplify_all(&f, vbits);
    let f = copies(&f);
    let f = simplify_all(&f, vbits);
    let f = copies(&f);
    dce(&f)
}

/// A memory access whose address folds to entry r1 + k inside the frame but was not promoted
/// (doc/pcvr-design.md: the sign that promotion and SSA must iterate).
pub fn lint(f: &Func<SV>, vbits: &dyn Fn(&SV) -> u64, frame: u64) -> Vec<String> {
    let defs = pure_defs(f);
    let def = |x: &SV| defs.get(x).cloned();
    let c = Ctx { vbits, def: &def };
    let r1: SV = (V::Reg("r1".into()), 0);
    let mut out = vec![];
    for (bi, blk) in f.blocks.iter().enumerate() {
        for s in &blk.stmts {
            let (ea, n) = match s {
                S::Load { ea, n, .. } | S::Store { ea, n, .. } => (ea, *n),
                S::Zero { ea, .. } => (ea, 128),
                _ => continue,
            };
            if let Some((Some(b), k)) = lin(ea, &c, 0) {
                let k = k as i64;
                if b == r1 && -(frame as i64) <= k && k + n as i64 <= 0 {
                    out.push(format!("block {bi} ({:?}): an unpromoted frame access at r1_0 {k:+#x}, {n} bytes", f.ea.get(&bi)));
                }
            }
        }
    }
    out
}
