//! Slot promotion (LLVM mem2reg's promotability rule with exact-match slots, no splitting): a slot
//! is an (offset k from the entry r1, size n) inside the frame [-F, 0) such that every access
//! with a known address that overlaps its bytes is exactly (k, n). Its accesses become variable
//! accesses that assert their address; every other access asserts it misses all slots (emit.rs).
use std::collections::{BTreeMap, BTreeSet};

use crate::ir::*;
use crate::stack::{self, Seen, State, Val};

pub type Slot = (i64, u64);

fn access(s: &Stmt) -> (u64, bool) {
    match s {
        Stmt::Load { n, .. } => (*n, false),
        Stmt::Store { n, .. } => (*n, true),
        _ => unreachable!(),
    }
}

fn with_acc(s: &Stmt, acc: Access) -> Stmt {
    match s.clone() {
        Stmt::Load { dst, n, ea, .. } => Stmt::Load { dst, n, ea, acc },
        Stmt::Store { n, ea, v, .. } => Stmt::Store { n, ea, v, acc },
        x => x,
    }
}

fn in_frame(k: i64, n: u64, frame: u64) -> bool {
    -(frame as i64) <= k && k + n as i64 <= 0
}

/// the known-address accesses (k, n) of the routine, and those of them that are loads
fn accesses(cfg: &Cfg, inn: &BTreeMap<u64, State>, outs: &dyn Fn(&str) -> Vec<String>) -> (BTreeSet<Slot>, BTreeSet<Slot>) {
    let (mut acc, mut loads) = (BTreeSet::new(), BTreeSet::new());
    for (p, st) in inn {
        stack::walk(&cfg.insns[p].body, st.clone(), outs, &mut |s| match s {
            Seen::Load(x, v) | Seen::Store(x, v) => {
                if let Some(Val::Lin(true, k)) = v {
                    let (n, store) = access(x);
                    acc.insert((k as i64, n));
                    if !store {
                        loads.insert((k as i64, n));
                    }
                }
                x.clone()
            }
            Seen::Call(x, _) => x.clone(),
        });
    }
    (acc, loads)
}

/// Mark the frame stores (the choice of guarantee lemma) and, when `lift`, promote the slots.
/// With `buffers` (frame bytes whose address escapes to callees), a slot is promoted only if it
/// misses every buffer and is loaded somewhere: what is only stored (the back chain) stays a frame
/// store, so the lifted slots can lie above the buffers (the frame checks then cover only them).
/// Also returns r1 at each call, as entry r1 + k, by the call's instruction address (where the
/// stack analysis knows it): pcvr decides the call's stack geometry from it (emit.rs, `geom`).
pub fn promote(cfg: &Cfg, frame: Option<u64>, lift: bool, buffers: &[Slot], outs: &dyn Fn(&str) -> Vec<String>) -> (Cfg, Vec<Slot>, BTreeMap<u64, i64>) {
    let inn = stack::analyse(cfg, outs);
    let mut r1_at: BTreeMap<u64, i64> = BTreeMap::new();
    for (p, st) in &inn {
        stack::walk(&cfg.insns[p].body, st.clone(), outs, &mut |s| match s {
            Seen::Call(x, Some(Val::Lin(true, k))) => {
                r1_at.insert(*p, k as i64);
                x.clone()
            }
            Seen::Load(x, _) | Seen::Store(x, _) | Seen::Call(x, _) => x.clone(),
        });
    }
    let Some(frame) = frame else { return (cfg.clone(), vec![], r1_at) };
    let (known, loads) = accesses(cfg, &inn, outs);
    let overlap = |a: &Slot, b: &Slot| a.0 < b.0 + b.1 as i64 && b.0 < a.0 + a.1 as i64;
    let escapes = |s: &Slot| !buffers.is_empty() && (!loads.contains(s) || buffers.iter().any(|b| overlap(s, b)));
    let slots: Vec<Slot> = if lift {
        known
            .iter()
            .filter(|s| in_frame(s.0, s.1, frame) && known.iter().all(|t| !overlap(s, t) || t == *s) && !escapes(s))
            .copied()
            .collect()
    } else {
        vec![]
    };
    let mut insns = cfg.insns.clone();
    for (p, st) in &inn {
        let (body, _) = stack::walk(&cfg.insns[p].body, st.clone(), outs, &mut |s| match s {
            Seen::Load(x, v) | Seen::Store(x, v) => match v {
                Some(Val::Lin(true, k)) => {
                    let (n, store) = access(x);
                    let k = k as i64;
                    if slots.contains(&(k, n)) {
                        with_acc(x, Access::Slot(k))
                    } else if store && in_frame(k, n, frame) {
                        with_acc(x, Access::Frame)
                    } else {
                        x.clone()
                    }
                }
                _ => x.clone(),
            },
            Seen::Call(x, _) => x.clone(),
        });
        insns.get_mut(p).unwrap().body = body;
    }
    (Cfg { insns, ..cfg.clone() }, slots, r1_at)
}
