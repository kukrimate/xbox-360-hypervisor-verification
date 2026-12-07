//! The IR: one node per machine instruction (keyed by its EA); its body is a small tree of
//! statements (P-code's forward branches inside an instruction become `If`), ending in jumps.
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Var {
    /// a canonical register
    Reg(String),
    /// a P-code unique (local to its instruction)
    Tmp(u64),
    /// a lifted stack slot at entry r1 + k
    Slot(i64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Opk {
    Trunc(u64),
    /// + - * & | ^ at a size
    Bin(&'static str, u64),
    Div(u64),
    Negate(u64),
    /// LZCOUNT: leading zero bits of an input of this size
    LzCount(u64),
    TwoComp(u64),
    /// == != < at a size
    Cmp(&'static str, u64),
    SLess(u64),
    Carry(u64),
    /// << >> at a size
    Shift(&'static str, u64),
    SRight(u64),
    ZExt(u64, u64),
    SExt(u64, u64),
    /// input size, byte offset, output size
    SubPiece(u64, u64, u64),
    BoolNegate,
    BoolBin(&'static str),
    /// bit shift, size: a part of a register
    RegRd(u64, u64),
    /// register size, bit shift, size: [register, value]
    RegWr(u64, u64, u64),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Var(Var),
    Const(u64),
    Op(Opk, Vec<Expr>),
}

#[derive(Clone, Debug)]
pub enum Target {
    /// a static successor
    Ea(u64),
    /// a computed jump (blr, bctr): its target is checked at the segment's exit
    Dyn(Expr),
    /// the return of inlined shared code: asserted to be its one call site
    InlRet(Expr, u64),
    /// after a call by contract: cur := LR, which the call set to the fall-through EA
    AfterCall(u64),
    /// a vector's rfid: the exit
    Exit,
    /// the panic (`stops`): the path ends with no obligation (SPEC §1)
    Stop,
    /// a computed jump to one of the spec's `jumps` targets
    Table(Expr, Vec<u64>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    /// any address: the guarantee is checked by StoreOK (or RangeStore under `writes`)
    Plain,
    /// an address in the routine's frame (the stack analysis): checked by FrameStore
    Frame,
    /// a lifted slot at entry r1 + k: the access asserts its address
    Slot(i64),
}

#[derive(Clone, Debug)]
pub enum Stmt {
    Set(Var, Expr),
    Load { dst: Var, n: u64, ea: Expr, acc: Access },
    Store { n: u64, ea: Expr, v: Expr, acc: Access },
    /// dcbzl: zero the 128-byte line holding ea
    Zero(Expr),
    /// the step is defined only for a nonzero divisor (at a size)
    NonZero(Expr, u64),
    Call(String),
    /// the value is one of the words (the target of a table call); the predicate that says so
    Member(Expr, String, Vec<u64>),
    /// a userop without effect (A1)
    Noop(u64),
    /// a userop that is not modelled
    Unmodelled(u64),
    If(Expr, Vec<Stmt>, Vec<Stmt>),
    Jump(Target),
}

#[derive(Clone, Debug)]
pub struct Insn {
    /// image offset
    pub off: u64,
    pub txt: String,
    /// the P-code uniques it uses
    pub uniq: BTreeSet<u64>,
    pub body: Vec<Stmt>,
    /// static successors
    pub succ: BTreeSet<u64>,
    /// ends in a computed jump
    pub dynamic: bool,
}

#[derive(Clone, Debug)]
pub struct Cfg {
    pub insns: BTreeMap<u64, Insn>,
    pub entry: u64,
    /// the entry, then the loop heads (EAs)
    pub cuts: Vec<u64>,
}

/// a callee's interface, from its generated method
#[derive(Clone, Debug)]
pub struct Contract {
    pub name: String,
    pub entry: u64,
    pub params: Vec<String>,
    /// registers it writes (then own and mem)
    pub outs: Vec<String>,
    /// the outputs it restores (`saves`: ensures x == x_0); the stack analysis keeps r1 across
    pub saves: Vec<String>,
    /// its hole, an expression over the registers at the call
    pub hole: (String, String),
    /// a second hole (assumed contracts only): the callee keeps memory outside both
    pub hole2: Option<(String, String)>,
    /// its requires, ensures or ghost mention `mem` (forbidden for callees of lifted routines)
    pub mentions_mem: bool,
    /// it mentions `mem` only as loads of its stack arguments [r1 + K, + N) (`stackargs`) in its
    /// `requires`: allowed with lifted slots if each call checks they miss them (`_Args`)
    pub stackargs: Option<(u64, u64)>,
    /// `stack2`: its requires put hole2 in the caller's stack, so a call states its containment
    /// by HoleInStack, as for the first hole (doc/pcvr-design.md §16)
    pub stack2: bool,
    /// r1 - h1 at the entry, when the requires fix it (`r1 == h1 + 0x...`): a routine that
    /// implements the contract has its hole at a constant offset from r1 (emit.rs, `geom`)
    pub r1h1: Option<i64>,
    /// it keeps own (no `ghost` line: ensures own == own_0); a cut follows own through it
    pub keeps_own: bool,
}

/// every variable a statement list reads, and every one it writes
pub fn vars(stmts: &[Stmt], rd: &mut BTreeSet<Var>, wr: &mut BTreeSet<Var>) {
    fn ex(e: &Expr, rd: &mut BTreeSet<Var>) {
        match e {
            Expr::Var(v) => {
                rd.insert(v.clone());
            }
            Expr::Const(_) => {}
            Expr::Op(_, a) => a.iter().for_each(|x| ex(x, rd)),
        }
    }
    for s in stmts {
        match s {
            Stmt::Set(v, e) => {
                ex(e, rd);
                wr.insert(v.clone());
            }
            Stmt::Load { dst, ea, acc, .. } => {
                ex(ea, rd);
                if let Access::Slot(k) = acc {
                    rd.insert(Var::Slot(*k));
                }
                wr.insert(dst.clone());
            }
            Stmt::Store { ea, v, acc, .. } => {
                ex(ea, rd);
                ex(v, rd);
                if let Access::Slot(k) = acc {
                    wr.insert(Var::Slot(*k));
                }
            }
            Stmt::Zero(e) | Stmt::NonZero(e, _) | Stmt::Member(e, ..) => ex(e, rd),
            Stmt::If(c, a, b) => {
                ex(c, rd);
                vars(a, rd, wr);
                vars(b, rd, wr);
            }
            Stmt::Jump(Target::Dyn(e)) | Stmt::Jump(Target::InlRet(e, _)) | Stmt::Jump(Target::Table(e, _)) => ex(e, rd),
            Stmt::Jump(Target::AfterCall(_)) => {
                rd.insert(Var::Reg("LR".into()));
            }
            _ => {}
        }
    }
}
