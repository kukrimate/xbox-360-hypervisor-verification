//! SSA construction for a whole routine: reverse postorder, dominators (Cooper, Harvey and
//! Kennedy, "A Simple, Fast Dominance Algorithm", 2001), dominance frontiers (same paper), φ
//! placement on iterated dominance frontiers and renaming over the dominator tree (Cytron et al.,
//! 1991). Version 0 of a register, `own` and `mem` is its value at the routine's entry.
use std::collections::{BTreeMap, BTreeSet};

use crate::bb::*;
use crate::pcode::Res;

/// a versioned variable
pub type SV = (V, u32);

/// Blocks in reverse postorder from block 0, unreachable blocks dropped; block 0 stays first.
pub fn rpo_renumber(f: &Func<V>) -> Func<V> {
    let n = f.blocks.len();
    let mut seen = vec![false; n];
    let mut post = vec![];
    // iterative DFS: (block, next successor index)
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
    let blocks = post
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
    let ea = f.ea.iter().filter_map(|(b, a)| new.get(b).map(|nb| (*nb, *a))).collect();
    Func { blocks, ea }
}

/// Immediate dominators of blocks numbered in reverse postorder (idom[0] = 0).
pub fn idoms<X>(f: &Func<X>) -> Vec<usize> {
    let preds = preds(f);
    let n = f.blocks.len();
    let mut idom = vec![usize::MAX; n];
    idom[0] = 0;
    let intersect = |idom: &Vec<usize>, mut a: usize, mut b: usize| {
        while a != b {
            while a > b {
                a = idom[a];
            }
            while b > a {
                b = idom[b];
            }
        }
        a
    };
    let mut changed = true;
    while changed {
        changed = false;
        for b in 1..n {
            let mut new = usize::MAX;
            for &p in &preds[b] {
                if idom[p] != usize::MAX {
                    new = if new == usize::MAX { p } else { intersect(&idom, p, new) };
                }
            }
            if idom[b] != new {
                idom[b] = new;
                changed = true;
            }
        }
    }
    idom
}

pub fn dominates(idom: &[usize], a: usize, mut b: usize) -> bool {
    loop {
        if a == b {
            return true;
        }
        if b == 0 {
            return false;
        }
        b = idom[b];
    }
}

/// Every retreating edge (to a block not after its source in reverse postorder) must go to a
/// dominator of its source.
pub fn check_reducible<X>(f: &Func<X>, idom: &[usize]) -> Res<()> {
    for (u, b) in f.blocks.iter().enumerate() {
        for v in b.term.succs() {
            if v <= u && !dominates(idom, v, u) {
                return Err(format!("irreducible control flow: edge from block {u} to block {v}"));
            }
        }
    }
    Ok(())
}

fn frontiers<X>(f: &Func<X>, idom: &[usize]) -> Vec<BTreeSet<usize>> {
    let preds = preds(f);
    let mut df = vec![BTreeSet::new(); f.blocks.len()];
    for b in 0..f.blocks.len() {
        if preds[b].len() >= 2 {
            for &p in &preds[b] {
                let mut r = p;
                while r != idom[b] {
                    df[r].insert(b);
                    r = idom[r];
                }
            }
        }
    }
    df
}

/// the variables a statement defines
fn defs(s: &S<V>) -> Vec<V> {
    match s {
        S::Set(x, _) => vec![x.clone()],
        S::Load { dst, .. } => vec![dst.clone()],
        S::Store { out, .. } | S::Zero { out, .. } | S::Env { out, .. } => vec![out.clone()],
        S::Call { outs, .. } => outs.clone(),
        _ => vec![],
    }
}

struct Ren {
    stacks: BTreeMap<V, Vec<u32>>,
    next: BTreeMap<V, u32>,
}

impl Ren {
    fn cur(&self, v: &V) -> SV {
        match v {
            V::Entry(r) => (V::Reg(r.clone()), 0),
            _ => (v.clone(), self.stacks.get(v).and_then(|s| s.last().copied()).unwrap_or(0)),
        }
    }
    fn def(&mut self, v: &V, pushed: &mut Vec<V>) -> SV {
        let n = self.next.entry(v.clone()).or_insert(0);
        *n += 1;
        let k = *n;
        self.stacks.entry(v.clone()).or_default().push(k);
        pushed.push(v.clone());
        (v.clone(), k)
    }
    fn e(&self, e: &E<V>) -> E<SV> {
        map_e(e, &mut |v| E::Var(self.cur(v)))
    }
}

/// SSA form of a flattened routine (blocks in reverse postorder).
pub fn build(f: &Func<V>, idom: &[usize]) -> Func<SV> {
    let n = f.blocks.len();
    let preds = preds(f);
    let df = frontiers(f, idom);
    // φ placement: block 0 defines every variable (its entry value)
    let mut sites: BTreeMap<V, BTreeSet<usize>> = BTreeMap::new();
    for (b, blk) in f.blocks.iter().enumerate() {
        for s in &blk.stmts {
            for v in defs(s) {
                sites.entry(v).or_insert_with(|| BTreeSet::from([0])).insert(b);
            }
        }
    }
    let mut phis: Vec<Vec<V>> = vec![vec![]; n];
    for (v, ds) in &sites {
        let mut has: BTreeSet<usize> = BTreeSet::new();
        let mut work: Vec<usize> = ds.iter().copied().collect();
        while let Some(b) = work.pop() {
            for &d in &df[b] {
                if has.insert(d) {
                    phis[d].push(v.clone());
                    work.push(d);
                }
            }
        }
    }
    // renaming over the dominator tree
    let mut kids = vec![vec![]; n];
    for b in 1..n {
        kids[idom[b]].push(b);
    }
    let mut out: Vec<Block<SV>> = f
        .blocks
        .iter()
        .enumerate()
        .map(|(b, _)| Block {
            phis: phis[b].iter().map(|v| ((v.clone(), 0), vec![(v.clone(), 0); preds[b].len()])).collect(),
            stmts: vec![],
            term: T::Goto(usize::MAX),
        })
        .collect();
    let mut r = Ren { stacks: BTreeMap::new(), next: BTreeMap::new() };
    fn walk(b: usize, f: &Func<V>, preds: &[Vec<usize>], kids: &[Vec<usize>], r: &mut Ren, out: &mut Vec<Block<SV>>) {
        let mut pushed = vec![];
        for i in 0..out[b].phis.len() {
            let v = out[b].phis[i].0 .0.clone();
            out[b].phis[i].0 = r.def(&v, &mut pushed);
        }
        let mut stmts = vec![];
        for s in &f.blocks[b].stmts {
            let named = |r: &Ren, xs: &[(String, V)]| xs.iter().map(|(n, v)| (n.clone(), r.cur(v))).collect::<Vec<_>>();
            let x = match s {
                S::Comment(c) => S::Comment(c.clone()),
                S::Split => S::Split,
                S::Set(x, e) => {
                    let e = r.e(e);
                    S::Set(r.def(x, &mut pushed), e)
                }
                S::Load { dst, n, ea, mem } => {
                    let (ea, mem) = (r.e(ea), r.cur(mem));
                    S::Load { dst: r.def(dst, &mut pushed), n: *n, ea, mem }
                }
                S::Store { pc, n, ea, v, guard, own, mem, out: o } => {
                    let (ea, v, own, mem) = (r.e(ea), r.e(v), r.cur(own), r.cur(mem));
                    S::Store { pc: *pc, n: *n, ea, v, guard: *guard, own, mem, out: r.def(o, &mut pushed) }
                }
                S::Zero { pc, ea, own, mem, out: o } => {
                    let (ea, own, mem) = (r.e(ea), r.cur(own), r.cur(mem));
                    S::Zero { pc: *pc, ea, own, mem, out: r.def(o, &mut pushed) }
                }
                S::FrameGuard { pc, n, kk, own } => S::FrameGuard { pc: *pc, n: *n, kk: *kk, own: r.cur(own) },
                S::Assert(e, w) => S::Assert(r.e(e), w),
                S::In(e, p, ws) => S::In(r.e(e), p.clone(), ws.clone()),
                S::NonZero(e, z) => S::NonZero(r.e(e), *z),
                S::Call { name, ret, params, outs, live } => {
                    let ret = r.cur(ret);
                    let params = params.iter().map(|p| r.cur(p)).collect();
                    let outs = outs.iter().map(|o| r.def(o, &mut pushed)).collect();
                    S::Call { name: name.clone(), ret, params, outs, live: live.clone() }
                }
                S::Env { own, mem, out: o } => {
                    let (own, mem) = (r.cur(own), r.cur(mem));
                    S::Env { own, mem, out: r.def(o, &mut pushed) }
                }
                S::Hint(t, xs) => S::Hint(t.clone(), named(r, xs)),
                S::Inv(t, xs) => S::Inv(t.clone(), named(r, xs)),
                S::Noop(i) => S::Noop(*i),
                S::Unmodelled(i) => S::Unmodelled(*i),
            };
            stmts.push(x);
        }
        out[b].stmts = stmts;
        out[b].term = match &f.blocks[b].term {
            T::Goto(t) => T::Goto(*t),
            T::If(c, a, e) => T::If(r.e(c), *a, *e),
            T::Ret(xs) => T::Ret(xs.iter().map(|(o, v)| (o.clone(), r.cur(v))).collect()),
            T::Stop => T::Stop,
        };
        for s in f.blocks[b].term.succs() {
            for j in (0..preds[s].len()).filter(|&j| preds[s][j] == b) {
                for i in 0..out[s].phis.len() {
                    let v = out[s].phis[i].0 .0.clone();
                    out[s].phis[i].1[j] = r.cur(&v);
                }
            }
        }
        for &k in &kids[b] {
            walk(k, f, preds, kids, r, out);
        }
        for v in pushed {
            r.stacks.get_mut(&v).unwrap().pop();
        }
    }
    walk(0, f, &preds, &kids, &mut r, &mut out);
    Func { blocks: out, ea: f.ea.clone() }
}
