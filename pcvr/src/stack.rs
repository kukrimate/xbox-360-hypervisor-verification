//! Stack-height analysis: for each instruction, which variables hold `c` or `entry r1 + c` for a
//! known constant c. Kildall's worklist algorithm over the routine's CFG (loops included) with a
//! flat lattice per variable (constant propagation with one symbol). Untrusted: it only chooses
//! what the translator emits; every address it decides is asserted in the generated code.
use std::collections::{BTreeMap, VecDeque};

use crate::ir::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Val {
    /// c (false) or entry r1 + c (true)
    Lin(bool, u64),
}

/// variables not in the map are unknown (⊤)
pub type State = BTreeMap<Var, Val>;

pub fn eval(e: &Expr, st: &State) -> Option<Val> {
    use Val::Lin;
    match e {
        Expr::Var(v) => st.get(v).copied(),
        Expr::Const(c) => Some(Lin(false, *c)),
        Expr::Op(Opk::Trunc(8), a) => eval(&a[0], st),
        // x | x = x & x = x: the register move `or rD,rS,rS`
        Expr::Op(Opk::Bin("|" | "&", 8), a) if a[0] == a[1] => eval(&a[0], st),
        Expr::Op(Opk::Bin("+", 8), a) => match (eval(&a[0], st)?, eval(&a[1], st)?) {
            (Lin(x, i), Lin(y, j)) if !(x && y) => Some(Lin(x || y, i.wrapping_add(j))),
            _ => None,
        },
        Expr::Op(Opk::Bin("-", 8), a) => match (eval(&a[0], st)?, eval(&a[1], st)?) {
            (Lin(x, i), Lin(false, j)) => Some(Lin(x, i.wrapping_sub(j))),
            (Lin(true, i), Lin(true, j)) => Some(Lin(false, i.wrapping_sub(j))),
            _ => None,
        },
        _ => None,
    }
}

fn set(st: &mut State, v: &Var, x: Option<Val>) {
    match x {
        Some(x) => st.insert(v.clone(), x),
        None => st.remove(v),
    };
}

/// A memory access seen by the walker, with its address's abstract value.
pub enum Seen<'a> {
    Load(&'a Stmt, Option<Val>),
    Store(&'a Stmt, Option<Val>),
    /// a call, with r1's value before it (pcvr decides the call's stack geometry from it)
    Call(&'a Stmt, Option<Val>),
}

/// The transfer function of a statement list from state `st`: the rewritten statements (each load
/// and store passed through `f` with its address's value) and the state at each static jump.
pub fn walk(
    stmts: &[Stmt],
    mut st: State,
    outs: &dyn Fn(&str) -> Vec<String>,
    f: &mut dyn FnMut(Seen) -> Stmt,
) -> (Vec<Stmt>, Vec<(u64, State)>) {
    let mut out = vec![];
    let mut jumps = vec![];
    for s in stmts {
        match s {
            Stmt::Set(v, e) => {
                let x = eval(e, &st);
                set(&mut st, v, x);
                out.push(s.clone());
            }
            Stmt::Load { dst, ea, n, .. } => {
                let a = eval(ea, &st);
                out.push(f(Seen::Load(s, a)));
                // an 8-byte load from a stack cell whose value is known
                let x = match a {
                    Some(Val::Lin(true, k)) if *n == 8 => st.get(&Var::Slot(k as i64)).copied(),
                    _ => None,
                };
                set(&mut st, dst, x);
            }
            Stmt::Store { ea, v, n, .. } => {
                let a = eval(ea, &st);
                let x = eval(v, &st);
                out.push(f(Seen::Store(s, a)));
                // the stack cells (8 bytes at entry r1 + k) it may overlap lose their value;
                // an 8-byte store to a known cell gives it the stored value
                match a {
                    Some(Val::Lin(true, k)) => {
                        let k = k as i64;
                        st.retain(|c, _| !matches!(c, Var::Slot(j) if *j < k + *n as i64 && k < *j + 8));
                        if *n == 8 {
                            set(&mut st, &Var::Slot(k), x);
                        }
                    }
                    _ => st.retain(|c, _| !matches!(c, Var::Slot(_))),
                }
            }
            Stmt::Call(c) => {
                out.push(f(Seen::Call(s, st.get(&Var::Reg("r1".into())).copied())));
                for r in outs(c) {
                    st.remove(&Var::Reg(r));
                }
            }
            Stmt::If(c, a, b) => {
                let (a2, ja) = walk(a, st.clone(), outs, f);
                let (b2, jb) = walk(b, st.clone(), outs, f);
                jumps.extend(ja);
                jumps.extend(jb);
                out.push(Stmt::If(c.clone(), a2, b2));
            }
            Stmt::Jump(t) => {
                match t {
                    Target::Ea(a) | Target::InlRet(_, a) | Target::AfterCall(a) => jumps.push((*a, st.clone())),
                    Target::Table(_, ts) => jumps.extend(ts.iter().map(|&a| (a, st.clone()))),
                    Target::Dyn(_) | Target::Exit | Target::Stop => {}
                }
                out.push(s.clone());
            }
            _ => out.push(s.clone()),
        }
    }
    (out, jumps)
}

fn join(a: &State, b: &State) -> State {
    a.iter().filter(|(k, v)| b.get(k) == Some(v)).map(|(k, v)| (k.clone(), *v)).collect()
}

/// The state before each reachable instruction (Kildall). At the entry r1 = entry r1 + 0; a call
/// makes its callee's outputs unknown; the uniques are cleared at each instruction. The state also
/// holds the 8-byte stack cells (`Var::Slot(k)`, entry r1 + k) stored with a known value (a saved
/// r1 or pointer into the frame, reloaded by an inlined callee's epilogue); a call keeps them,
/// since each call asserts that the frame lies outside its callee's hole.
pub fn analyse(cfg: &Cfg, outs: &dyn Fn(&str) -> Vec<String>) -> BTreeMap<u64, State> {
    let mut inn: BTreeMap<u64, State> = BTreeMap::new();
    inn.insert(cfg.entry, State::from([(Var::Reg("r1".into()), Val::Lin(true, 0))]));
    let mut work = VecDeque::from([cfg.entry]);
    while let Some(p) = work.pop_front() {
        let st: State = inn[&p].iter().filter(|(k, _)| !matches!(k, Var::Tmp(_))).map(|(k, v)| (k.clone(), *v)).collect();
        let (_, jumps) = walk(&cfg.insns[&p].body, st, outs, &mut |s| match s {
            Seen::Load(x, _) | Seen::Store(x, _) | Seen::Call(x, _) => x.clone(),
        });
        for (q, s) in jumps {
            if !cfg.insns.contains_key(&q) {
                continue;
            }
            let new = match inn.get(&q) {
                None => s,
                Some(old) => join(old, &s),
            };
            if inn.get(&q) != Some(&new) {
                inn.insert(q, new);
                work.push_back(q);
            }
        }
    }
    inn
}
