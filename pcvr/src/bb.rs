//! The basic-block IR: the instruction trees of `ir` flattened into blocks of straight-line
//! statements with one terminator each. Variables are plain here; `ssa` versions them. Memory,
//! lock ownership and the entry values are explicit variables, so SSA treats them uniformly.
use std::collections::{BTreeMap, BTreeSet};

use crate::ir::{self, Access, Opk, Stmt as IStmt, Target};
use crate::pcode::Res;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum V {
    Reg(String),
    Tmp(u64),
    Slot(i64),
    Own,
    /// OwnNext's value, computed before the instruction at 0x1bc/0x1e8
    OwnNext,
    Mem,
    /// the value of a register at the routine's entry (`X_0`)
    Entry(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum E<X> {
    Var(X),
    Const(u64),
    Op(Opk, Vec<E<X>>),
    /// a Dafny function application (RealAddr, Load, OwnNext)
    Fun(&'static str, Vec<E<X>>),
}

/// how a store's guarantee is checked
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Guard {
    Plain,
    Frame,
}

#[derive(Clone, Debug)]
pub enum S<X> {
    Comment(String),
    Set(X, E<X>),
    /// dst := Load(mem, RealAddr(ea), n)
    Load { dst: X, n: u64, ea: E<X>, mem: X },
    /// mem_out := Store(mem_in, RealAddr(ea), n, v), with its guarantee
    Store { pc: u64, n: u64, ea: E<X>, v: E<X>, guard: Guard, own: X, mem: X, out: X },
    /// dcbzl
    Zero { pc: u64, ea: E<X>, own: X, mem: X, out: X },
    /// the guarantee of a lifted slot store (the real store still happens): the slot at r1_0 + kk,
    /// a constant offset in the frame (the address itself is tied to it by the "lifted slot" assert)
    FrameGuard { pc: u64, n: u64, kk: i64, own: X },
    /// an obligation: the value is nonzero
    Assert(E<X>, &'static str),
    /// an obligation: the value is one of the words, stated by the named predicate (hidden outside
    /// this check, so that other conditions see an atom, not a disjunction)
    In(E<X>, String, Vec<u64>),
    NonZero(E<X>, u64),
    /// outs := Callee(h1, ret, params..., own, mem) (outs: the callee's outputs, then own, mem);
    /// `live`: the lifted slots live after the call (`slot_liveness`), the ones its hole must miss
    Call { name: String, ret: X, params: Vec<X>, outs: Vec<X>, live: Vec<i64> },
    /// one environment step: mem_out := Env(h1, own, mem_in)
    Env { own: X, mem: X, out: X },
    /// a spec line (hint) with its variables
    Hint(String, Vec<(String, X)>),
    /// `assert {:split_here} true;`: a basic-block leader starts a new verification condition
    Split,
    /// a loop's invariants (at its header), with their variables
    Inv(Vec<String>, Vec<(String, X)>),
    Noop(u64),
    Unmodelled(u64),
}

#[derive(Clone, Debug)]
pub enum T<X> {
    Goto(usize),
    If(E<X>, usize, usize),
    /// return: the outputs' values (written registers, then own, mem)
    Ret(Vec<(V, X)>),
    /// the panic (`stops`): the path ends with no obligation (SPEC §1)
    Stop,
}

#[derive(Clone, Debug)]
pub struct Block<X> {
    /// φs: destination, then one operand per predecessor (in `preds` order)
    pub phis: Vec<(X, Vec<X>)>,
    pub stmts: Vec<S<X>>,
    pub term: T<X>,
}

#[derive(Clone, Debug)]
pub struct Func<X> {
    pub blocks: Vec<Block<X>>,
    /// the instruction EA where each block starts, if it starts one
    pub ea: BTreeMap<usize, u64>,
}

impl<X> T<X> {
    pub fn succs(&self) -> Vec<usize> {
        match self {
            T::Goto(b) => vec![*b],
            T::If(_, a, b) => vec![*a, *b],
            T::Ret(_) | T::Stop => vec![],
        }
    }
}

pub fn preds<X>(f: &Func<X>) -> Vec<Vec<usize>> {
    let mut p = vec![vec![]; f.blocks.len()];
    for (i, b) in f.blocks.iter().enumerate() {
        for s in b.term.succs() {
            p[s].push(i);
        }
    }
    p
}

/// the variables an expression reads
pub fn reads<X: Clone>(e: &E<X>, out: &mut Vec<X>) {
    match e {
        E::Var(x) => out.push(x.clone()),
        E::Const(_) => {}
        E::Op(_, a) | E::Fun(_, a) => a.iter().for_each(|x| reads(x, out)),
    }
}

pub fn map_e<X, Y>(e: &E<X>, f: &mut dyn FnMut(&X) -> E<Y>) -> E<Y> {
    match e {
        E::Var(x) => f(x),
        E::Const(c) => E::Const(*c),
        E::Op(k, a) => E::Op(*k, a.iter().map(|x| map_e(x, f)).collect()),
        E::Fun(n, a) => E::Fun(n, a.iter().map(|x| map_e(x, f)).collect()),
    }
}

/// What flattening needs to know about the routine.
pub struct Info<'a> {
    pub entry: u64,
    /// the routine's written registers (its outputs)
    pub outs: Vec<String>,
    pub slots: Vec<(i64, u64)>,
    pub callee_io: &'a dyn Fn(&str) -> (Vec<String>, Vec<String>),
    pub hints: &'a BTreeMap<u64, Vec<String>>,
    pub loops: BTreeMap<u64, Vec<String>>,
    /// the cut points (EAs; doc/pcvr-design.md §20): their Inv also names mem, own and the outputs,
    /// the state the cut's facts are about
    pub cuts: std::collections::BTreeSet<u64>,
    /// names that are spec variables (registers, slots, own) for hints and invariants
    pub names: &'a dyn Fn(&str) -> Option<V>,
}

const OWN_STEPS: [u64; 2] = [0x1bc, 0x1e8];

fn conv(e: &ir::Expr) -> E<V> {
    match e {
        ir::Expr::Var(ir::Var::Reg(r)) => E::Var(V::Reg(r.clone())),
        ir::Expr::Var(ir::Var::Tmp(t)) => E::Var(V::Tmp(*t)),
        ir::Expr::Var(ir::Var::Slot(k)) => E::Var(V::Slot(*k)),
        ir::Expr::Const(c) => E::Const(*c),
        ir::Expr::Op(k, a) => E::Op(*k, a.iter().map(conv).collect()),
    }
}

fn var(v: &ir::Var) -> V {
    match v {
        ir::Var::Reg(r) => V::Reg(r.clone()),
        ir::Var::Tmp(t) => V::Tmp(*t),
        ir::Var::Slot(k) => V::Slot(*k),
    }
}

pub fn eq(a: E<V>, b: E<V>) -> E<V> {
    E::Op(Opk::Cmp("==", 8), vec![a, b])
}

pub fn k(c: u64) -> E<V> {
    E::Const(c)
}

pub fn r1_at(k: i64) -> E<V> {
    E::Op(Opk::Bin("+", 8), vec![E::Var(V::Entry("r1".into())), E::Const(k as u64)])
}

fn spec_vars(text: &[String], names: &dyn Fn(&str) -> Option<V>) -> Vec<(String, V)> {
    let mut seen = std::collections::BTreeSet::new();
    let mut out = vec![];
    for t in text {
        for w in crate::spec::idents(t) {
            if let Some(v) = names(&w) {
                if seen.insert(w.clone()) {
                    out.push((w, v));
                }
            }
        }
    }
    out
}

struct Fl<'a> {
    cfg: &'a ir::Cfg,
    info: &'a Info<'a>,
    blocks: Vec<Block<V>>,
    start: BTreeMap<u64, usize>,
    /// the instructions after which the environment step stays (`env_points`)
    env_at: std::collections::BTreeSet<u64>,
}

/// Environment steps only where another thread's step is observable (user, 2026-12-07): an
/// instruction that touches only registers, its lifted slots and its frame commutes with every
/// step of the others (they keep our stack), so the step after it moves before it and merges with
/// the previous one (EnvMerge: Rely and StackKeepX compose; lib/Lift.dfy). The step stays after
/// the entry instruction (so every path has one to merge into), after every instruction with a
/// load or store of other memory, a call, a lock step or an unmodelled operation, and before an
/// instruction whose hint names `mem_pre` (the memory before the last step).
fn env_points(cfg: &ir::Cfg, info: &Info) -> std::collections::BTreeSet<u64> {
    fn private(ss: &[IStmt]) -> bool {
        ss.iter().all(|s| match s {
            IStmt::Load { acc, .. } | IStmt::Store { acc, .. } => !matches!(acc, Access::Plain),
            IStmt::Call(_) | IStmt::Unmodelled(_) => false,
            IStmt::If(_, x, y) => private(x) && private(y),
            _ => true,
        })
    }
    let pre_hint = |p: &u64| {
        cfg.insns.get(p).and_then(|x| info.hints.get(&x.off)).is_some_and(|hs| hs.iter().any(|h| h.contains("mem_pre")))
    };
    cfg.insns
        .iter()
        .filter(|(p, x)| **p == cfg.entry || OWN_STEPS.contains(p) || !private(&x.body) || x.succ.iter().any(pre_hint))
        .map(|(p, _)| *p)
        .collect()
}

impl Fl<'_> {
    fn new_block(&mut self) -> usize {
        self.blocks.push(Block { phis: vec![], stmts: vec![], term: T::Goto(usize::MAX) });
        self.blocks.len() - 1
    }

    fn target(&self, a: u64) -> Res<usize> {
        self.start.get(&a).copied().ok_or(format!("a jump to {a:#x} leaves the routine: not supported"))
    }

    /// the end of the instruction at `pc` on one path: OwnNext, the environment step
    fn end_insn(&mut self, b: usize, pc: u64) {
        let st = &mut self.blocks[b].stmts;
        if OWN_STEPS.contains(&pc) {
            st.push(S::Set(V::Own, E::Var(V::OwnNext)));
        }
        if self.env_at.contains(&pc) {
            st.push(S::Env { own: V::Own, mem: V::Mem, out: V::Mem });
        }
    }

    /// the statements `ss` of the instruction at `pc` into block `b`; returns the block where
    /// control continues (None: every path jumped)
    fn stmts(&mut self, pc: u64, ss: &[IStmt], mut b: usize) -> Res<Option<usize>> {
        for s in ss {
            let push = |fl: &mut Self, x: S<V>| fl.blocks[b].stmts.push(x);
            match s {
                IStmt::Set(v, e) => push(self, S::Set(var(v), conv(e))),
                IStmt::Load { dst, n, ea, acc } => match acc {
                    Access::Slot(kk) => {
                        push(self, S::Assert(eq(conv(ea), r1_at(*kk)), "the lifted slot"));
                        push(self, S::Set(var(dst), E::Var(V::Slot(*kk))));
                    }
                    _ => push(self, S::Load { dst: var(dst), n: *n, ea: conv(ea), mem: V::Mem }),
                },
                IStmt::Store { n, ea, v, acc } => match acc {
                    Access::Slot(kk) => {
                        push(self, S::Assert(eq(conv(ea), r1_at(*kk)), "the lifted slot"));
                        push(self, S::FrameGuard { pc, n: *n, kk: *kk, own: V::Own });
                        let v = conv(v);
                        let v = if *n < 8 { E::Op(Opk::Trunc(*n), vec![v]) } else { v };
                        push(self, S::Set(V::Slot(*kk), v));
                    }
                    a => {
                        let guard = if *a == Access::Frame { Guard::Frame } else { Guard::Plain };
                        push(self, S::Store { pc, n: *n, ea: conv(ea), v: conv(v), guard, own: V::Own, mem: V::Mem, out: V::Mem })
                    }
                },
                IStmt::Zero(ea) => push(self, S::Zero { pc, ea: conv(ea), own: V::Own, mem: V::Mem, out: V::Mem }),
                IStmt::NonZero(e, sz) => push(self, S::NonZero(conv(e), *sz)),
                IStmt::Call(name) => {
                    let (params, outs) = (self.info.callee_io)(name);
                    let mut o: Vec<V> = outs.into_iter().map(V::Reg).collect();
                    o.extend([V::Own, V::Mem]);
                    push(self, S::Call { name: name.clone(), ret: V::Reg("LR".into()), params: params.into_iter().map(V::Reg).chain([V::Own, V::Mem]).collect(), outs: o, live: vec![] });
                }
                IStmt::Member(e, p, ws) => push(self, S::In(conv(e), p.clone(), ws.clone())),
                IStmt::Noop(i) => push(self, S::Noop(*i)),
                IStmt::Unmodelled(i) => push(self, S::Unmodelled(*i)),
                IStmt::If(c, x, y) => {
                    let (bx, by) = (self.new_block(), self.new_block());
                    self.blocks[b].term = T::If(conv(c), bx, by);
                    let ex = self.stmts(pc, x, bx)?;
                    let ey = self.stmts(pc, y, by)?;
                    if ex.is_none() && ey.is_none() {
                        return Ok(None);
                    }
                    let join = self.new_block();
                    for e in [ex, ey].into_iter().flatten() {
                        self.blocks[e].term = T::Goto(join);
                    }
                    b = join;
                }
                IStmt::Jump(t) => {
                    match t {
                        Target::Ea(a) => {
                            self.end_insn(b, pc);
                            self.blocks[b].term = T::Goto(self.target(*a)?);
                        }
                        Target::Dyn(e) => {
                            self.blocks[b].stmts.push(S::Assert(eq(conv(e), E::Var(V::Entry("ret".into()))), "a computed jump returns"));
                            self.end_insn(b, pc);
                            let mut outs: Vec<(V, V)> = self.info.outs.iter().map(|r| (V::Reg(r.clone()), V::Reg(r.clone()))).collect();
                            outs.extend([(V::Own, V::Own), (V::Mem, V::Mem)]);
                            self.blocks[b].term = T::Ret(outs);
                        }
                        Target::InlRet(e, rt) => {
                            self.blocks[b].stmts.push(S::Assert(eq(conv(e), k(*rt)), "the inlined code returns to its call site"));
                            self.end_insn(b, pc);
                            self.blocks[b].term = T::Goto(self.target(*rt)?);
                        }
                        Target::Stop => {
                            self.blocks[b].term = T::Stop;
                        }
                        Target::Exit => {
                            // rfid: no environment step after the exit
                            let mut outs: Vec<(V, V)> = self.info.outs.iter().map(|r| (V::Reg(r.clone()), V::Reg(r.clone()))).collect();
                            outs.extend([(V::Own, V::Own), (V::Mem, V::Mem)]);
                            self.blocks[b].term = T::Ret(outs);
                        }
                        Target::Table(e, ts) => {
                            // a branch to each of the spec's targets; the last arm asserts its target (the
                            // defined-step obligation: the jump goes to one of them)
                            let t = conv(e);
                            self.end_insn(b, pc);
                            let mut cur = b;
                            for (i, &a) in ts.iter().enumerate() {
                                let tb = self.target(a)?;
                                if i + 1 == ts.len() {
                                    self.blocks[cur].stmts.push(S::Assert(eq(t.clone(), k(a)), "the computed jump goes to a table target"));
                                    self.blocks[cur].term = T::Goto(tb);
                                } else {
                                    let nb = self.new_block();
                                    self.blocks[cur].term = T::If(eq(t.clone(), k(a)), tb, nb);
                                    cur = nb;
                                }
                            }
                        }
                        Target::AfterCall(a) => {
                            self.blocks[b].stmts.push(S::Assert(eq(E::Var(V::Reg("LR".into())), k(*a)), "the call returns after the bl"));
                            self.end_insn(b, pc);
                            self.blocks[b].term = T::Goto(self.target(*a)?);
                        }
                    }
                    return Ok(None);
                }
            }
        }
        Ok(Some(b))
    }
}

/// the instruction stores to memory: its store guard gets a verification condition of its own
fn stores(ss: &[IStmt]) -> bool {
    ss.iter().any(|s| match s {
        IStmt::Store { acc, .. } => !matches!(acc, Access::Slot(_)),
        IStmt::Zero(_) => true,
        IStmt::If(_, x, y) => stores(x) || stores(y),
        _ => false,
    })
}

/// Flatten the instruction trees. Block 0 is the entry block: the slots' initial values, then a
/// jump to the first instruction.
pub fn flatten(cfg: &ir::Cfg, info: &Info) -> Res<Func<V>> {
    let mut fl = Fl { cfg, info, blocks: vec![], start: BTreeMap::new(), env_at: env_points(cfg, info) };
    let entry = fl.new_block();
    for &pc in cfg.insns.keys() {
        let b = fl.new_block();
        fl.start.insert(pc, b);
    }
    let mut init = vec![];
    for &(kk, n) in &info.slots {
        let a = E::Fun("RealAddr", vec![r1_at(kk)]);
        init.push(S::Set(V::Slot(kk), E::Fun("Load", vec![E::Var(V::Mem), a, E::Const(n)])));
    }
    fl.blocks[entry].stmts = init;
    fl.blocks[entry].term = T::Goto(fl.target(info.entry)?);
    // the basic-block leaders: the successors of an instruction with two or more, and a sole
    // successor that is not the next instruction
    let mut leaders = std::collections::BTreeSet::new();
    for (&pc, x) in &fl.cfg.insns {
        let next = x.succ.len() == 1 && x.succ.contains(&(pc + 4));
        if !next {
            leaders.extend(x.succ.iter().copied());
        }
    }
    let mut ea = BTreeMap::new();
    for (&pc, x) in &fl.cfg.insns {
        let b = fl.start[&pc];
        ea.insert(b, pc);
        let mut head = vec![];
        // a cut point's facts start a verification condition of their own, checked once at the join;
        // so does a spec `check` (spec.rs renders it as a hint ending in "// check")
        let check = info.hints.get(&x.off).is_some_and(|hs| hs.iter().any(|h| h.ends_with("// check")));
        if leaders.contains(&pc) || stores(&x.body) || info.loops.contains_key(&pc) || check {
            head.push(S::Split);
        }
        if let Some(inv) = info.loops.get(&pc) {
            let mut xs = spec_vars(inv, info.names);
            if info.cuts.contains(&pc) {
                let state = [("mem".to_string(), V::Mem), ("own".to_string(), V::Own)].into_iter().chain(info.outs.iter().map(|r| (r.clone(), V::Reg(r.clone()))));
                for (w, v) in state {
                    if !xs.iter().any(|x| x.0 == w) {
                        xs.push((w, v));
                    }
                }
            }
            head.push(S::Inv(inv.clone(), xs.into_iter().collect()));
        }
        head.push(S::Comment(format!("@0x{pc:x}: {}", x.txt)));
        for h in info.hints.get(&x.off).into_iter().flatten() {
            head.push(S::Hint(h.clone(), spec_vars(std::slice::from_ref(h), info.names)));
        }
        if OWN_STEPS.contains(&pc) {
            head.push(S::Set(
                V::OwnNext,
                E::Fun("OwnNext", vec![E::Const(pc), E::Var(V::Reg("RESERVE".into())), E::Var(V::Reg("r3".into())), E::Var(V::Own)]),
            ));
        }
        fl.blocks[b].stmts = head;
        if fl.stmts(pc, &x.body, b)?.is_some() {
            return Err(format!("{pc:#x}: the instruction does not end in a jump"));
        }
    }
    Ok(Func { blocks: fl.blocks, ea })
}

/// the slots an expression reads
fn e_slots(e: &E<V>, out: &mut BTreeSet<i64>) {
    match e {
        E::Var(V::Slot(k)) => {
            out.insert(*k);
        }
        E::Var(_) | E::Const(_) => {}
        E::Op(_, xs) | E::Fun(_, xs) => xs.iter().for_each(|x| e_slots(x, out)),
    }
}

fn v_slot(x: &V, out: &mut BTreeSet<i64>) {
    if let V::Slot(k) = x {
        out.insert(*k);
    }
}

/// the slots a statement reads and writes (a slot store is `Set` of the slot, its full width)
fn stmt_slots(s: &S<V>) -> (BTreeSet<i64>, BTreeSet<i64>) {
    let (mut u, mut d) = (BTreeSet::new(), BTreeSet::new());
    match s {
        S::Set(x, e) => {
            e_slots(e, &mut u);
            v_slot(x, &mut d);
        }
        S::Load { dst, ea, mem, .. } => {
            e_slots(ea, &mut u);
            v_slot(mem, &mut u);
            v_slot(dst, &mut d);
        }
        S::Store { ea, v, own, mem, out, .. } => {
            e_slots(ea, &mut u);
            e_slots(v, &mut u);
            [own, mem].iter().for_each(|x| v_slot(x, &mut u));
            v_slot(out, &mut d);
        }
        S::Zero { ea, own, mem, out, .. } => {
            e_slots(ea, &mut u);
            [own, mem].iter().for_each(|x| v_slot(x, &mut u));
            v_slot(out, &mut d);
        }
        S::FrameGuard { own, .. } => v_slot(own, &mut u),
        S::Assert(e, _) | S::In(e, ..) | S::NonZero(e, _) => e_slots(e, &mut u),
        S::Call { ret, params, outs, .. } => {
            v_slot(ret, &mut u);
            params.iter().for_each(|x| v_slot(x, &mut u));
            outs.iter().for_each(|x| v_slot(x, &mut d));
        }
        S::Env { own, mem, out } => {
            [own, mem].iter().for_each(|x| v_slot(x, &mut u));
            v_slot(out, &mut d);
        }
        // hints and invariants read the slots they name
        S::Hint(_, xs) | S::Inv(_, xs) => xs.iter().for_each(|(_, x)| v_slot(x, &mut u)),
        S::Comment(_) | S::Split | S::Noop(_) | S::Unmodelled(_) => {}
    }
    (u, d)
}

/// Liveness of the lifted slots (the textbook backward analysis, iterated to a fixpoint), and at
/// each call the slots live after it: a callee's hole must miss those (doc/pcvr-design.md §11);
/// a dead slot it covers is never read again before it is written.
pub fn slot_liveness(f: &mut Func<V>) {
    let n = f.blocks.len();
    let term_uses = |t: &T<V>| {
        let mut u = BTreeSet::new();
        match t {
            T::If(e, ..) => e_slots(e, &mut u),
            T::Ret(xs) => xs.iter().for_each(|(_, x)| v_slot(x, &mut u)),
            T::Goto(_) | T::Stop => {}
        }
        u
    };
    // live-in of a block from its live-out
    let through = |b: &Block<V>, out: &BTreeSet<i64>| {
        let mut live = out.clone();
        live.extend(term_uses(&b.term));
        for s in b.stmts.iter().rev() {
            let (u, d) = stmt_slots(s);
            for k in d {
                live.remove(&k);
            }
            live.extend(u);
        }
        live
    };
    let mut live_in: Vec<BTreeSet<i64>> = vec![BTreeSet::new(); n];
    let mut changed = true;
    while changed {
        changed = false;
        for i in (0..n).rev() {
            let out: BTreeSet<i64> = f.blocks[i].term.succs().iter().flat_map(|&s| live_in[s].iter().copied()).collect();
            let inn = through(&f.blocks[i], &out);
            if inn != live_in[i] {
                live_in[i] = inn;
                changed = true;
            }
        }
    }
    for i in 0..n {
        let mut live: BTreeSet<i64> = f.blocks[i].term.succs().iter().flat_map(|&s| live_in[s].iter().copied()).collect();
        live.extend(term_uses(&f.blocks[i].term));
        for s in f.blocks[i].stmts.iter_mut().rev() {
            let (u, d) = stmt_slots(s);
            if let S::Call { live: l, .. } = s {
                *l = live.iter().copied().collect();
            }
            for k in d {
                live.remove(&k);
            }
            live.extend(u);
        }
    }
}
