//! Automatic cut points (doc/pcvr-design.md §21): a long routine becomes several small Dafny
//! methods, as the spec's `cut` lines do by hand (§20). Boogie's work before the first goal, and
//! each query's, grow faster than the method; small methods keep both small.
//!
//! Greedy, bottom-up (postorder): an instruction's region is itself and its successors' regions up
//! to the cuts, the code its piece would contain (shared exits included); when that reaches
//! `every` instructions and the instruction is eligible, it is a cut. Eligible: a block start (a
//! join, a branch target, a call's return point) in no cycle, so that the code from it never
//! reaches back (a cut inside a loop is an error in emit.rs), and not a loop head. What crosses the cut is carried by emit.rs (items 2-7 of §20/§21), and the head
//! proves each fact, so a cut placed here can make a goal fail but never hide one.

use crate::ir::Cfg;
use std::collections::{BTreeMap, BTreeSet};

/// the image offsets of the cuts to add; `fixed`: the EAs of the spec's cuts
pub fn place(cfg: &Cfg, fixed: &BTreeSet<u64>, every: usize, min_total: usize) -> Vec<u64> {
    if cfg.insns.len() < min_total {
        return vec![];
    }
    let mut preds: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    for (&pc, x) in &cfg.insns {
        for &s in &x.succ {
            if cfg.insns.contains_key(&s) {
                preds.entry(s).or_default().push(pc);
            }
        }
    }
    // reverse postorder (iterative DFS)
    let mut order = vec![];
    let mut seen = BTreeSet::new();
    let mut stack = vec![(cfg.entry, false)];
    while let Some((pc, done)) = stack.pop() {
        if done {
            order.push(pc);
            continue;
        }
        if !cfg.insns.contains_key(&pc) || !seen.insert(pc) {
            continue;
        }
        stack.push((pc, true));
        for &s in cfg.insns[&pc].succ.iter().rev() {
            if !seen.contains(&s) {
                stack.push((s, false));
            }
        }
    }
    order.reverse();
    // in a cycle: reaches itself
    let in_cycle = |pc: u64| -> bool {
        let mut work: Vec<u64> = cfg.insns[&pc].succ.iter().copied().collect();
        let mut vis = BTreeSet::new();
        while let Some(x) = work.pop() {
            if x == pc {
                return true;
            }
            if cfg.insns.contains_key(&x) && vis.insert(x) {
                work.extend(cfg.insns[&x].succ.iter().copied());
            }
        }
        false
    };
    let leader = |pc: u64| -> bool {
        let ps = preds.get(&pc).map(|v| v.as_slice()).unwrap_or(&[]);
        ps.len() != 1 || cfg.insns[&ps[0]].succ.len() > 1 || cfg.insns[&ps[0]].dynamic || cfg.insns[&ps[0]].txt.starts_with("bl ")
    };
    let heads: BTreeSet<u64> = cfg.cuts.iter().copied().collect();
    // bottom-up: an instruction's region is itself and its successors' regions up to the cuts
    // (what its piece would contain); back edges are left out (loops are never cut)
    let pos: BTreeMap<u64, usize> = order.iter().enumerate().map(|(i, &pc)| (pc, i)).collect();
    let mut region: BTreeMap<u64, BTreeSet<u64>> = BTreeMap::new();
    let mut cut: BTreeSet<u64> = fixed.clone();
    let mut out = vec![];
    for &pc in order.iter().rev() {
        let mut rg: BTreeSet<u64> = BTreeSet::from([pc]);
        for s in &cfg.insns[&pc].succ {
            if pos.get(s).is_some_and(|&j| j > pos[&pc]) && !cut.contains(s) {
                rg.extend(region[s].iter().copied());
            }
        }
        if rg.len() >= every && pc != cfg.entry && !cut.contains(&pc) && leader(pc) && !heads.contains(&pc) && !in_cycle(pc) {
            cut.insert(pc);
            out.push(cfg.insns[&pc].off);
        }
        region.insert(pc, rg);
    }
    out
}
