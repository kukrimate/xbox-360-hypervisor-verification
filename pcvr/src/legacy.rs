//! Dafny text for a routine (pcv.py `gen`): the state datatype, the context/frame/post/invariant
//! predicates, one method per cut-point segment (a tree that follows the control flow, per-conjunct
//! exit checks), and a driver that composes the segments by cut-point induction. With lifted
//! slots: slot fields in the state, the slot obligations of doc/pcvr-design.md.
use std::collections::{BTreeMap, BTreeSet};

use crate::ir::*;
use crate::lift::creg;
use crate::ops;
use crate::pcode::{ea_of, Program, Res};
use crate::slots::Slot;
use crate::spec::{idents, subst, Routine};

pub struct Opts {
    pub iso: bool,
    pub split: bool,
}

/// a segment with more paths needs a cut point
const MAXPATHS: u64 = 64;
/// the steps whose lock ownership changes (OwnNext, Spec.lean ownNext)
const OWN_STEPS: [u64; 2] = [0x1bc, 0x1e8];

pub fn slot_name(k: i64) -> String {
    if k < 0 { format!("sl_m{:x}", -k) } else { format!("sl_p{k:x}") }
}

fn off_expr(base: &str, k: i64) -> String {
    if k < 0 { format!("{base} - 0x{:x}", -k) } else { format!("{base} + 0x{k:x}") }
}

fn var(v: &Var) -> String {
    match v {
        Var::Reg(n) => n.clone(),
        Var::Tmp(o) => format!("u{o:x}"),
        Var::Slot(k) => slot_name(*k),
    }
}

pub fn expr(e: &Expr) -> String {
    match e {
        Expr::Var(v) => var(v),
        Expr::Const(c) => ops::konst(*c),
        Expr::Op(k, a) => {
            let a: Vec<String> = a.iter().map(expr).collect();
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

/// `s.` (not after `.` or a word) → `t.`
fn at_t(e: &str) -> String {
    let b = e.as_bytes();
    let mut out = String::new();
    for (i, ch) in e.char_indices() {
        let starts = ch == 's'
            && b.get(i + 1) == Some(&b'.')
            && (i == 0 || !(b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_' || b[i - 1] == b'.'));
        out.push(if starts { 't' } else { ch });
    }
    out
}

fn isin(v: &str, s: &BTreeSet<u64>) -> String {
    if s.is_empty() {
        return "false".into();
    }
    s.iter().map(|p| format!("{v} == 0x{p:x}")).collect::<Vec<_>>().join(" || ")
}

pub fn parse_num(s: &str) -> Option<u64> {
    let t = s.trim().replace('_', "");
    match t.strip_prefix("0x") {
        Some(h) => u64::from_str_radix(h, 16).ok(),
        None => t.parse().ok(),
    }
}

/// what the statements of one routine render against
struct G<'a> {
    n: String,
    r: &'a Routine,
    contracts: &'a BTreeMap<String, Contract>,
    hole: (String, String),
    writes: Option<(String, String)>,
    noncut: BTreeSet<u64>,
    lifted: bool,
}

impl G<'_> {
    fn stmts(&self, pc: u64, ss: &[Stmt], ind: &str, out: &mut Vec<String>) {
        let (hl, hn) = (&self.hole.0, &self.hole.1);
        let n_ = &self.n;
        for s in ss {
            let mut b = |l: String| out.push(format!("{ind}{l}"));
            match s {
                Stmt::Set(v, e) => b(format!("{} := {};", var(v), expr(e))),
                Stmt::Member(..) => b("assert false;  // table calls: structured output only".into()),
                Stmt::Load { dst, n, ea, acc } => match acc {
                    Access::Slot(k) => {
                        b(format!("assert {} == {};  // the lifted slot", expr(ea), off_expr("s0.r1", *k)));
                        b(format!("{} := {};", var(dst), slot_name(*k)));
                    }
                    _ if self.lifted => {
                        b(format!("{{ var la := RealAddr({});", expr(ea)));
                        b(format!("  assert {n_}_Out(la, {n}, s0.r1);  // misses the slots"));
                        b(format!("  {} := Load(mem, la, {n}); }}", var(dst)));
                    }
                    _ => b(format!("{} := Load(mem, RealAddr({}), {n});", var(dst), expr(ea))),
                },
                Stmt::Store { n, ea, v, acc } => {
                    let frame = self.r.frame.as_deref().unwrap_or("");
                    b("{".into());
                    b(format!("  var ea := {};", expr(ea)));
                    if let Access::Slot(k) = acc {
                        b(format!("  assert ea == {};  // the lifted slot", off_expr("s0.r1", *k)));
                        b(format!("  FrameStore(h1, 0x{pc:x}, own, s0.r1, {frame}, ea, {n});  // Guar for the real store"));
                        let v = expr(v);
                        let v = if *n < 8 { ops::trunc(*n, &v) } else { v };
                        b(format!("  {} := {v};", slot_name(*k)));
                        b("}".into());
                        continue;
                    }
                    b("  var ra := RealAddr(ea);".into());
                    b(format!("  var v := {};", expr(v)));
                    let ok = if *acc == Access::Frame {
                        format!("FrameStore(h1, 0x{pc:x}, own, s0.r1, {frame}, ea, {n});  // in the frame below r1")
                    } else if let Some((d, wn)) = &self.writes {
                        format!("RangeStore(h1, {d}, {wn}, ea, {n}, 0x{pc:x}, own);  // inside [d, d + n)")
                    } else {
                        format!("assert StoreOK(h1, 0x{pc:x}, own, {hl}, {hn}, ra, {n}) by {{ reveal StoreOK(); }}")
                    };
                    b(format!("  {ok}  // Guar: the store is allowed (StoreT), and inside the frame"));
                    if self.lifted {
                        b(format!("  assert {n_}_Out(ra, {n}, s0.r1);  // misses the slots"));
                    }
                    b(format!("  KeptStore(h1, 0x{pc:x}, own, {hl}, {hn}, s0.mem, mem, ra, {n}, {n}, v);"));
                    b(format!("  mem := Store(mem, ra, {n}, v);"));
                    b("}".into());
                }
                Stmt::Zero(ea) => {
                    b("{".into());
                    b(format!("  var line := RealAddr({} & !127);", expr(ea)));
                    b(format!("  assert StoreOK(h1, 0x{pc:x}, own, {hl}, {hn}, line, 128) by {{ reveal StoreOK(); }}  // Guar"));
                    if self.lifted {
                        b(format!("  assert {n_}_Out(line, 128, s0.r1);  // misses the slots"));
                    }
                    b(format!("  KeptZero(h1, 0x{pc:x}, own, {hl}, {hn}, s0.mem, mem, line, 128);"));
                    b("  mem := Zero(mem, line, 128);".into());
                    b("}".into());
                }
                Stmt::NonZero(e, sz) => b(format!("assert {} & Mask({sz}) != 0;  // step defined", expr(e))),
                Stmt::Call(name) => {
                    let c = &self.contracts[name];
                    let outs: Vec<String> = c.outs.iter().cloned().chain(["own".into(), "mem".into()]).collect();
                    b("{".into());
                    b(format!("  var c_lo: bv64 := {}; var c_len: bv64 := {}; var m_pre := mem;", c.hole.0, c.hole.1));
                    b(format!("  {} := {name}(h1, LR, {}, own, mem);  // by contract", outs.join(", "), c.params.join(", ")));
                    b(format!("  KeptCall(h1, {hl}, {hn}, c_lo, c_len, s0.mem, m_pre, mem);"));
                    b("  KeptStackX(h1, c_lo, c_len, m_pre, mem);".into());
                    if self.lifted {
                        b(format!("  assert {n_}_Miss(c_lo, c_len, s0.r1);  // the slots lie outside the callee's hole"));
                    }
                    b("}".into());
                }
                Stmt::Noop(i) => b(format!("// userop {i}: no effect (A1)")),
                Stmt::Unmodelled(i) => b(format!("assert false;  // userop {i} is not modelled")),
                Stmt::If(c, x, y) => {
                    b(format!("if {} != 0 {{", expr(c)));
                    self.stmts(pc, x, &format!("{ind}  "), out);
                    out.push(format!("{ind}}} else {{"));
                    self.stmts(pc, y, &format!("{ind}  "), out);
                    out.push(format!("{ind}}}"));
                }
                Stmt::Jump(t) => match t {
                    Target::Ea(a) => b(format!("cur := 0x{a:x};")),
                    Target::Exit | Target::Stop | Target::Table(..) => b("assert false;  // vectors: structured output only".into()),
                    Target::Dyn(e) => {
                        b(format!("cur := {};", expr(e)));
                        b(format!("assert !({});  // a computed jump reaches a cut point or leaves", isin("cur", &self.noncut)));
                    }
                    Target::InlRet(e, rt) => {
                        b(format!("assert {} == 0x{rt:x};  // the inlined code returns to its call site", expr(e)));
                        b(format!("cur := 0x{rt:x};"));
                    }
                    Target::AfterCall(_) => b("cur := LR;".into()),
                },
            }
        }
    }
}

pub fn gen(p: &Program, r: &Routine, cfg: &Cfg, slots: &[Slot], contracts: &BTreeMap<String, Contract>, o: &Opts) -> Res<(String, Contract)> {
    let n = &r.name;
    let st = format!("{n}_St");
    let lifted = !slots.is_empty();
    // the registers read or written, and those written
    let (mut rd, mut wr) = (BTreeSet::new(), BTreeSet::new());
    for x in cfg.insns.values() {
        vars(&x.body, &mut rd, &mut wr);
    }
    let reg = |v: &Var| if let Var::Reg(n) = v { Some(n.clone()) } else { None };
    let mut used: BTreeSet<String> = rd.iter().chain(wr.iter()).filter_map(reg).collect();
    let mut written: BTreeSet<String> = wr.iter().filter_map(reg).collect();
    for x in cfg.insns.values() {
        let mut calls = vec![];
        fn find(ss: &[Stmt], out: &mut Vec<String>) {
            for s in ss {
                match s {
                    Stmt::Call(c) => out.push(c.clone()),
                    Stmt::If(_, a, b) => {
                        find(a, out);
                        find(b, out);
                    }
                    _ => {}
                }
            }
        }
        find(&x.body, &mut calls);
        for c in calls {
            let c = &contracts[&c];
            used.extend(c.params.iter().cloned());
            used.extend(c.outs.iter().cloned());
            written.extend(c.outs.iter().cloned());
            if lifted && c.mentions_mem {
                return Err(format!("{n}: callee {} mentions mem in its contract: not allowed with lifted slots (A13)", c.name));
            }
        }
    }
    if cfg.insns.keys().any(|pc| OWN_STEPS.contains(pc)) {
        used.extend(["RESERVE".to_string(), "r3".to_string()]);
    }
    // the registers the spec mentions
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
    let f: Vec<String> = used.into_iter().collect();
    let written: Vec<String> = written.into_iter().collect();
    let sizes: BTreeMap<&str, u64> = p.canon.iter().map(|c| (c.2.as_str(), c.1)).collect();
    // `modifies` may name sub-registers (cr0 in crall): the bits of each canonical register the
    // routine may change
    let mut modmask: BTreeMap<String, u64> = BTreeMap::new();
    for m in &r.modifies {
        let &(o_, s_) = p.regs.get(m).ok_or(format!("modifies: unknown register {m}"))?;
        let (cn, co, cs) = creg(p, o_, s_)?;
        let sh = 8 * (co + cs - o_ - s_);
        *modmask.entry(cn).or_default() |= ops::mask(s_) << sh;
    }
    let frame = |reg: &str| -> Option<String> {
        let full = ops::mask(sizes[reg]);
        let mm = modmask.get(reg).copied().unwrap_or(0);
        if mm == full {
            None
        } else if mm == 0 {
            Some(format!("s.{reg} == s0.{reg}"))
        } else {
            Some(format!("(s.{reg} ^ s0.{reg}) & 0x{:x} == 0", full & !mm))
        }
    };
    let slot_names: Vec<String> = slots.iter().map(|s| slot_name(s.0)).collect();
    let fields: Vec<String> = f.iter().cloned().chain(slot_names.iter().cloned()).chain(["own".into(), "mem".into()]).collect();
    let fset: BTreeSet<&str> = fields.iter().map(|s| s.as_str()).collect();
    for e in r.ensures.iter().chain(r.ghost.iter()) {
        if lifted && idents(e).iter().any(|w| w == "mem" || slot_names.contains(w)) {
            return Err(format!("{n}: the postcondition may not mention mem or slots with lifted slots (A13): {e}"));
        }
    }
    // a spec expression over the state `s` and the entry state `s0`
    let sub = |e: &str, entry: bool| {
        subst(e, |w| {
            if let Some(b) = w.strip_suffix("_0") {
                if fset.contains(b) {
                    return Some(format!("s0.{b}"));
                }
            }
            if fset.contains(w) {
                return Some(if entry { format!("s0.{w}") } else { format!("s.{w}") });
            }
            None
        })
    };
    // a hint: registers are the segment's locals, X_0 the entry's
    let sub0 = |e: &str| subst(e, |w| w.strip_suffix("_0").filter(|b| fset.contains(b)).map(|b| format!("s0.{b}")));
    let hole = r.hole.clone().unwrap_or(("0".into(), "0".into()));
    let hole = (sub(&hole.0, true), sub(&hole.1, true));
    let internal: BTreeSet<u64> = cfg.insns.keys().copied().collect();
    let cuts = &cfg.cuts;
    let noncut: BTreeSet<u64> = internal.iter().copied().filter(|p| !cuts.contains(p)).collect();
    let mut l: Vec<String> = vec![format!("// Generated by pcvr from {} -- do not edit.", r.file), String::new()];
    let decl = |v: &[String]| v.iter().map(|x| format!("{x}: bv64")).collect::<Vec<_>>().join(", ");
    l.push(format!("datatype {st} = {st}({}, own: bv16, mem: Mem)", decl(&f.iter().cloned().chain(slot_names.iter().cloned()).collect::<Vec<_>>())));
    l.push(String::new());
    let pred = |name: &str, args: &str, body: &[String]| format!("ghost predicate {name}({args}) {{\n  {}\n}}", body.join(" &&\n  "));
    // the context: facts about the entry state that hold throughout
    let mut ctx = vec!["ValidH1(h1)".into(), "J(s0.mem)".into(), "JR(s0.mem)".into(), format!("!({})", isin("ret", &internal))];
    if f.contains(&"LR".to_string()) {
        ctx.push("s0.LR == ret".into());
    }
    ctx.extend(f.iter().filter(|x| sizes[x.as_str()] < 8).map(|x| format!("s0.{x} & !Mask({}) == 0", sizes[x.as_str()])));
    ctx.extend(r.requires.iter().map(|e| format!("({})", sub(e, true))));
    l.push(pred(&format!("{n}_Ctx"), &format!("h1: bv64, ret: bv64, s0: {st}"), &ctx));
    let mut fr = vec![format!("MemPost(h1, {}, {}, s0.mem, s.mem)", hole.0, hole.1)];
    fr.extend(written.iter().filter(|x| sizes[x.as_str()] < 8).map(|x| format!("s.{x} & !Mask({}) == 0", sizes[x.as_str()])));
    fr.extend(f.iter().filter(|x| !written.contains(x)).map(|x| format!("s.{x} == s0.{x}")));
    l.push(pred(&format!("{n}_Frame"), &format!("h1: bv64, s0: {st}, s: {st}"), &fr));
    // each exit predicate's conjuncts: an exit asserts them one by one (one small query each) and
    // then folds the predicate from them
    let mut conj: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut post: Vec<String> = written.iter().filter_map(|x| frame(x)).collect();
    post.push(sub(r.ghost.as_deref().unwrap_or("own == own_0"), false));
    post.extend(r.ensures.iter().map(|e| format!("({})", sub(e, false))));
    let with_frame = |body: &[String]| -> Vec<String> { std::iter::once(format!("{n}_Frame(h1, s0, s)")).chain(body.iter().cloned()).collect() };
    l.push(pred(&format!("{n}_Post"), &format!("h1: bv64, s0: {st}, s: {st}"), &with_frame(&post)));
    conj.insert("Post".into(), fr.iter().chain(post.iter()).cloned().collect());
    let loops: BTreeMap<u64, &crate::spec::Loop> = r.loops.iter().map(|(a, v)| (ea_of(*a), v)).collect();
    for c in cuts {
        let facts: Vec<String> = match loops.get(c) {
            Some(lp) => {
                // registers restored before the exit (`saves`) are free at the cut points
                let mut v: Vec<String> = written.iter().filter(|x| !r.saves.contains(x)).filter_map(|x| frame(x)).collect();
                v.extend(lp.inv.iter().map(|e| format!("({})", sub(e, false))));
                v.push(sub(lp.ghost.as_deref().unwrap_or("own == own_0"), false));
                v
            }
            None => vec!["s == s0".into()],
        };
        conj.insert(format!("Inv_{c:x}"), fr.iter().chain(facts.iter()).cloned().collect());
        l.push(pred(&format!("{n}_Inv_{c:x}"), &format!("h1: bv64, s0: {st}, s: {st}"), &with_frame(&facts)));
    }
    // the slot obligations (lib/Lift.dfy)
    if lifted {
        let sa = |s: &Slot| format!("RealAddr({})", off_expr("r1_0", s.0));
        let and = |v: Vec<String>| v.join(" &&\n  ");
        l.push(format!("predicate {n}_Out(q: bv64, n: bv64, r1_0: bv64) {{\n  {}\n}}", and(slots.iter().map(|s| format!("Apart(q, n, {}, {})", sa(s), s.1)).collect())));
        l.push(format!("predicate {n}_Miss(lo: bv64, len: bv64, r1_0: bv64) {{\n  {}\n}}", and(slots.iter().map(|s| format!("Clear(lo, len, {}, {})", sa(s), s.1)).collect())));
        let mut inn: Vec<String> = slots.iter().map(|s| format!("SlotIn(h1, lo, len, {}, {})", sa(s), s.1)).collect();
        for (i, a) in slots.iter().enumerate() {
            for b in &slots[i + 1..] {
                inn.push(format!("Apart({}, {}, {}, {})", sa(a), a.1, sa(b), b.1));
            }
        }
        l.push(format!("predicate {n}_SlotsIn(h1: bv64, lo: bv64, len: bv64, r1_0: bv64) {{\n  {}\n}}", and(inn)));
    }
    l.push(String::new());
    let g = G {
        n: n.clone(),
        r,
        contracts,
        hole: hole.clone(),
        writes: r.writes.as_ref().map(|(d, wn)| (sub(d, true), sub(wn, true))),
        noncut: noncut.clone(),
        lifted,
    };
    let tuple = |xs: &[String]| format!("{st}({})", xs.join(", "));
    // segments
    for &c in cuts {
        let succs = |p: u64| &cfg.insns[&p].succ;
        let mut seen = BTreeSet::from([c]);
        let mut stack = vec![c];
        while let Some(p) = stack.pop() {
            for &q in succs(p) {
                if noncut.contains(&q) && seen.insert(q) {
                    stack.push(q);
                }
            }
        }
        let inner = |p: u64| -> Vec<u64> { succs(p).iter().copied().filter(|q| noncut.contains(q) && seen.contains(q)).collect() };
        // Kahn's topological order (pcv.py's, to report a loop without a cut point)
        let mut indeg: BTreeMap<u64, usize> = seen.iter().map(|&p| (p, 0)).collect();
        for &p in &seen {
            for q in inner(p) {
                *indeg.get_mut(&q).unwrap() += 1;
            }
        }
        let mut order = vec![];
        let mut work: std::collections::VecDeque<u64> = seen.iter().copied().filter(|p| indeg[p] == 0).collect();
        while let Some(p) = work.pop_front() {
            order.push(p);
            for q in inner(p) {
                let d = indeg.get_mut(&q).unwrap();
                *d -= 1;
                if *d == 0 {
                    work.push_back(q);
                }
            }
        }
        if order.len() != seen.len() || order[0] != c {
            let left: Vec<String> = seen.iter().filter(|p| !order.contains(p)).take(8).map(|p| format!("{p:#x}")).collect();
            return Err(format!("{n}: a loop without a cut point among {}", left.join(", ")));
        }
        let leaves = |p: u64| cfg.insns[&p].dynamic || succs(p).iter().any(|q| !noncut.contains(q));
        let to_ret = |p: u64| cfg.insns[&p].dynamic || succs(p).iter().any(|q| !internal.contains(q));
        let exits: BTreeSet<u64> = seen.iter().flat_map(|&p| succs(p).iter().copied()).filter(|q| cuts.contains(q)).collect();
        let toret = seen.iter().any(|&p| to_ret(p));
        let mut ens: Vec<String> = exits.iter().map(|d| format!("(next == 0x{d:x} && {n}_Inv_{d:x}(h1, s0, t))")).collect();
        if toret {
            ens.push(format!("(next == ret && {n}_Post(h1, s0, t))"));
        }
        let iso = if o.iso { "{:isolate_assertions} " } else { "" };
        l.push(format!("method {iso}{n}_Seg_{c:x}(h1: bv64, ret: bv64, s0: {st}, s: {st}) returns (t: {st}, next: bv64)"));
        l.push(format!("  requires {n}_Ctx(h1, ret, s0) && {n}_Inv_{c:x}(h1, s0, s)"));
        l.push(format!("  ensures {}", ens.join(" ||\n          ")));
        if !r.calls.is_empty() {
            l.push("  decreases *".into());
        }
        l.push("{".into());
        l.push(format!("  {}", fields.iter().map(|x| format!("var {x} := s.{x};")).collect::<Vec<_>>().join(" ")));
        // every definition hidden but the routine's own assertions; the user may reveal more
        let mut preds: Vec<String> = vec![format!("{n}_Ctx"), format!("{n}_Frame"), format!("{n}_Post")];
        preds.extend(cuts.iter().map(|d| format!("{n}_Inv_{d:x}")));
        preds.push("MemPost".into());
        for cn in &r.calls {
            preds.extend(["Ctx", "Frame", "Post"].iter().map(|k| format!("{cn}_{k}")));
        }
        if lifted {
            preds.extend([format!("{n}_Out"), format!("{n}_Miss"), "Apart".into(), "Clear".into()]);
        }
        preds.extend(r.reveal.iter().cloned());
        l.push(format!("  hide *; reveal {};", preds.join(", ")));
        l.push(format!("  var cur: bv64 := 0x{c:x};"));
        // the segment as a tree that follows the control flow (E14): each instruction's block, then
        // a dispatch on cur to its successors in the segment, or the exit check where it leaves
        let mut npaths: BTreeMap<u64, u64> = BTreeMap::new();
        for &p in order.iter().rev() {
            let k = inner(p).iter().map(|q| npaths[q]).sum::<u64>() + if leaves(p) { 1 } else { 0 };
            npaths.insert(p, k);
        }
        if npaths[&c] > MAXPATHS {
            return Err(format!("{n}: segment 0x{c:x} has {} paths (limit {MAXPATHS}): add a cut point", npaths[&c]));
        }
        let checks = |k: &str| conj[k].iter().map(|e| format!("assert {};", at_t(e))).collect::<Vec<_>>().join(" ");
        fn emit_insn(
            p: u64,
            ind: &str,
            l: &mut Vec<String>,
            env: &dyn Fn(u64, &str, &mut Vec<String>),
            inner: &dyn Fn(u64) -> Vec<u64>,
            leave: &dyn Fn(u64, &str, &mut Vec<String>),
            leaves: &dyn Fn(u64) -> bool,
        ) {
            env(p, ind, l);
            let inn = inner(p);
            for (i, &q) in inn.iter().enumerate() {
                l.push(format!("{ind}{} cur == 0x{q:x} {{", if i == 0 { "if" } else { "} else if" }));
                emit_insn(q, &format!("{ind}  "), l, env, inner, leave, leaves);
            }
            if leaves(p) {
                let xi = if inn.is_empty() { ind.to_string() } else { format!("{ind}  ") };
                if !inn.is_empty() {
                    l.push(format!("{ind}}} else {{"));
                }
                leave(p, &xi, l);
                if !inn.is_empty() {
                    l.push(format!("{ind}}}"));
                }
            } else if !inn.is_empty() {
                l.push(format!("{ind}}} else {{ assert false; }}  // no other successor"));
            }
        }
        // one instruction's block: hints, its statements, the environment step
        let env = |p: u64, ind: &str, l: &mut Vec<String>| {
            let x = &cfg.insns[&p];
            l.push(format!("{ind}// @0x{p:x}: {}", x.txt));
            l.push(format!("{ind}{{"));
            let bi = format!("{ind}  ");
            if o.split {
                l.push(format!("{bi}assert {{:split_here}} true;"));
            }
            for u in &x.uniq {
                l.push(format!("{bi}var u{u:x}: bv64;"));
            }
            for h in r.hints.get(&x.off).into_iter().flatten() {
                l.push(format!("{bi}{}  // hint", sub0(h)));
            }
            if OWN_STEPS.contains(&p) {
                l.push(format!("{bi}var own_next := OwnNext(0x{p:x}, RESERVE, r3, own);"));
            }
            g.stmts(p, &x.body, &bi, l);
            if OWN_STEPS.contains(&p) {
                l.push(format!("{bi}own := own_next;"));
            }
            l.push(format!("{bi}{{ var m1 := mem; mem := Env(h1, own, mem); KeptEnv(h1, own, {}, {}, s0.mem, m1, mem);", hole.0, hole.1));
            l.push(format!("{bi}}}"));
            l.push(format!("{ind}}}"));
        };
        // leaving the segment: the target's assertion, on this path
        let leave = |p: u64, xi: &str, l: &mut Vec<String>| {
            l.push(format!("{xi}t := {}; next := cur;", tuple(&fields)));
            let mut chk: Vec<String> = exits
                .iter()
                .filter(|d| succs(p).contains(d))
                .map(|d| format!("if next == 0x{d:x} {{ {} assert {n}_Inv_{d:x}(h1, s0, t); }}", checks(&format!("Inv_{d:x}"))))
                .collect();
            chk.push(if to_ret(p) {
                format!("{{ assert next == ret; {} assert {n}_Post(h1, s0, t); }}", checks("Post"))
            } else {
                "{ assert false; }  // no other successor".into()
            });
            l.push(format!("{xi}{}", chk.join(" else ")));
            l.push(format!("{xi}return;"));
        };
        emit_insn(c, "  ", &mut l, &env, &inner, &leave, &leaves);
        l.push("  assert false;  // unreachable: every path leaves at a cut point or the exit".into());
        l.push("}".into());
        l.push(String::new());
    }
    // the driver: the routine's contract, from its segments (the cut-point induction, checked)
    let init = |s: &Slot| format!("Load(mem_0, RealAddr({}), {})", off_expr("r1_0", s.0), s.1);
    let s0: Vec<String> = f.iter().map(|x| format!("{x}_0")).chain(slots.iter().map(init)).chain(["own_0".into(), "mem_0".into()]).collect();
    let sr: Vec<String> = f
        .iter()
        .map(|x| if written.contains(x) { x.clone() } else { format!("{x}_0") })
        .chain(slots.iter().map(init))
        .chain(["own".into(), "mem".into()])
        .collect();
    let (s0, sr) = (tuple(&s0), tuple(&sr));
    l.push(format!("method {n}(h1: bv64, ret: bv64, {}, own_0: bv16, mem_0: Mem)", f.iter().map(|x| format!("{x}_0: bv64")).collect::<Vec<_>>().join(", ")));
    l.push(format!("  returns ({}own: bv16, mem: Mem)", written.iter().map(|x| format!("{x}: bv64, ")).collect::<String>()));
    l.push(format!("  requires {n}_Ctx(h1, ret, {s0})"));
    l.push(format!("  ensures {n}_Post(h1, {s0}, {sr})"));
    l.push("  decreases *".into());
    l.push("{".into());
    l.push(format!("  var s0 := {s0}; var s := s0; var pc: bv64 := 0x{:x};", cfg.entry));
    l.push(format!("  KeptRefl(h1, {}, {}, s0.mem);", hole.0, hole.1));
    if lifted {
        l.push(format!("  assert {n}_SlotsIn(h1, {}, {}, s0.r1);  // the slots: on our stack, in our hole, disjoint (A13)", hole.0, hole.1));
    }
    l.push("  while true".into());
    l.push(format!("    invariant {}", cuts.iter().map(|c| format!("(pc == 0x{c:x} && {n}_Inv_{c:x}(h1, s0, s))")).collect::<Vec<_>>().join(" || ")));
    l.push("    decreases *".into());
    l.push("  {".into());
    l.push("    var next: bv64;".into());
    for (k, c) in cuts.iter().enumerate() {
        l.push(format!("    {} pc == 0x{c:x} {{ s, next := {n}_Seg_{c:x}(h1, ret, s0, s);", if k == 0 { "if" } else { "} else if" }));
    }
    l.push("    }".into());
    l.push("    if next == ret {".into());
    l.push(format!("      {}", written.iter().chain(["own".to_string(), "mem".to_string()].iter()).map(|x| format!("{x} := s.{x};")).collect::<Vec<_>>().join(" ")));
    l.push("      return;".into());
    l.push("    }".into());
    l.push("    pc := next;".into());
    l.push("  }".into());
    l.push("}".into());
    let mentions_mem = r.requires.iter().chain(r.ensures.iter()).chain(r.ghost.iter()).any(|e| idents(e).iter().any(|w| w == "mem"));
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
    Ok((l.join("\n") + "\n", contract))
}
