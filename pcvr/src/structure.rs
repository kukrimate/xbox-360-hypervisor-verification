//! Structured control flow from a reducible CFG: Ramsey, "Beyond Relooper: recursive translation
//! of unstructured control flow to structured control flow", ICFP 2022 (doTree, nodeWithin,
//! doBranch). Blocks are numbered in reverse postorder, so an edge u → v is a back edge iff v <= u.
//! A merge node (two or more forward in-edges) is placed after a labelled block that its
//! predecessors break out of; a loop header becomes a labelled `while true` that back edges
//! continue.

#[derive(Debug)]
pub enum Code {
    Seq(Vec<Code>),
    /// the statements of a block (not its φs or terminator)
    Block(usize),
    /// the two-way terminator of a block
    If(usize, Box<Code>, Box<Code>),
    /// `label l_b: while true { ... }`
    Loop(usize, Box<Code>),
    /// `label b_b: { ... }`: a break continues at b's code, which follows
    Labeled(usize, Box<Code>),
    /// the φ copies of the edge from → to
    Edge(usize, usize),
    Continue(usize),
    Break(usize),
    /// the return terminator of a block
    Ret(usize),
}

pub struct G<'a> {
    pub succ: &'a dyn Fn(usize) -> Vec<usize>,
    pub is_if: &'a dyn Fn(usize) -> bool,
    pub preds: Vec<Vec<usize>>,
    pub idom: Vec<usize>,
}

impl G<'_> {
    fn merge(&self, b: usize) -> bool {
        self.preds[b].iter().filter(|&&p| p < b).count() >= 2
    }
    fn header(&self, b: usize) -> bool {
        self.preds[b].iter().any(|&p| p >= b)
    }

    pub fn do_tree(&self, x: usize) -> Code {
        // the dominator-tree children of x that are merge nodes, latest (outermost) first
        let mut ys: Vec<usize> = (0..self.idom.len()).filter(|&b| b != 0 && self.idom[b] == x && self.merge(b)).collect();
        ys.sort_by(|a, b| b.cmp(a));
        let body = self.node_within(x, &ys);
        if self.header(x) {
            Code::Loop(x, Box::new(body))
        } else {
            body
        }
    }

    fn node_within(&self, x: usize, ys: &[usize]) -> Code {
        match ys.split_first() {
            None => {
                let s = (self.succ)(x);
                let tail = match s.len() {
                    0 => Code::Ret(x),
                    1 => self.do_branch(x, s[0]),
                    _ => {
                        assert!((self.is_if)(x));
                        Code::If(x, Box::new(self.do_branch(x, s[0])), Box::new(self.do_branch(x, s[1])))
                    }
                };
                Code::Seq(vec![Code::Block(x), tail])
            }
            Some((&y, rest)) => Code::Seq(vec![Code::Labeled(y, Box::new(self.node_within(x, rest))), self.do_tree(y)]),
        }
    }

    fn do_branch(&self, x: usize, t: usize) -> Code {
        let jump = if t <= x {
            Code::Continue(t)
        } else if self.merge(t) {
            Code::Break(t)
        } else {
            self.do_tree(t)
        };
        Code::Seq(vec![Code::Edge(x, t), jump])
    }
}
