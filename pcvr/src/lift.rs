//! P-code of a routine's instructions → IR (pcv.py `insn`/`op`/`call`, same checks).
use std::collections::{BTreeMap, BTreeSet};

use crate::ir::*;
use crate::pcode::{ea_of, Op, Program, Res, Sp, Vn};
use crate::spec::Routine;

const SPACE_RAM: u64 = 433;
const SPACE_CONST: u64 = 48;
const LR_OFF: u64 = 4160;
const CR0_OFF: u64 = 2304;
const XERSO_OFF: u64 = 1024;
/// Hv/Program.lean `userops`
const NOOP_USEROPS: [u64; 9] = [79, 18, 13, 119, 69, 73, 3, 5, 14];
const USEROP_STWCX: u64 = 75;
const USEROP_DCBZL: u64 = 8;
const USEROP_RFID: u64 = 63;

/// the canonical register holding (off, size): (name, offset, size)
pub fn creg(p: &Program, off: u64, size: u64) -> Res<(String, u64, u64)> {
    for (o, s, n) in &p.canon {
        if *o <= off && off + size <= o + s {
            if *s > 8 {
                return Err(format!("register {n} wider than 8 bytes is not supported"));
            }
            return Ok((n.clone(), *o, *s));
        }
    }
    Err(format!("register varnode ({off}, {size}) is in no register"))
}

pub fn lift(p: &Program, r: &Routine, contracts: &BTreeMap<String, Contract>) -> Res<Cfg> {
    let mut offs = vec![];
    for &(lo, hi) in &r.ranges {
        for a in (lo..=hi).step_by(4) {
            if !p.insns.contains_key(&a) {
                return Err(format!("{}: no instruction at {a:#x}", r.name));
            }
            offs.push(a);
        }
    }
    let entry = ea_of(r.entry);
    let mut cuts = vec![entry];
    let mut heads: Vec<u64> = r.loops.keys().map(|&a| ea_of(a)).filter(|&c| c != entry).collect();
    heads.sort();
    cuts.extend(heads);
    let eas: BTreeSet<u64> = offs.iter().map(|&a| ea_of(a)).collect();
    for c in &cuts {
        if !eas.contains(c) {
            return Err(format!("{}: cut point {c:#x} is not an instruction of the routine", r.name));
        }
    }
    let mut insns = BTreeMap::new();
    for &off in &offs {
        insns.insert(ea_of(off), insn(p, r, contracts, off)?);
    }
    Ok(Cfg { insns, entry, cuts })
}

/// the instruction's P-code with the Pcode/Load.lean fixes: a failed store conditional sets
/// CR0 = XER[SO]; bl's link value is relocated with the PC (`link`); ba/bla are absolute
fn fixed_ops(p: &Program, off: u64) -> (Vec<Op>, bool, Option<usize>) {
    let x = &p.insns[&off];
    let mut ops = x.pcode.clone();
    if x.txt.starts_with("stwcx.") || x.txt.starts_with("stdcx.") {
        ops.insert(
            0,
            Op {
                opc: "INT_AND".into(),
                out: Some(Vn { sp: Sp::Reg, off: CR0_OFF, size: 1 }),
                ins: vec![Vn { sp: Sp::Reg, off: XERSO_OFF, size: 1 }, Vn { sp: Sp::Const, off: 1, size: 1 }],
            },
        );
    }
    let link = ops.iter().position(|o| {
        o.opc == "COPY"
            && matches!(&o.out, Some(v) if v.sp == Sp::Reg && v.off == LR_OFF)
            && o.ins[0].sp == Sp::Const
            && o.ins[0].off == off + x.len
    });
    let absb = x.txt.starts_with("ba ") || x.txt.starts_with("bla ");
    (ops, absb, link)
}

struct L<'a> {
    p: &'a Program,
    r: &'a Routine,
    contracts: &'a BTreeMap<String, Contract>,
    off: u64,
    pc: u64,
    ops: Vec<Op>,
    absb: bool,
    link: Option<usize>,
}

fn insn(p: &Program, r: &Routine, contracts: &BTreeMap<String, Contract>, off: u64) -> Res<Insn> {
    let (ops, absb, link) = fixed_ops(p, off);
    let x = &p.insns[&off];
    let uniq = ops
        .iter()
        .flat_map(|o| o.out.iter().chain(o.ins.iter()))
        .filter(|v| v.sp == Sp::Unique)
        .map(|v| v.off)
        .collect();
    let l = L { p, r, contracts, off, pc: ea_of(off), ops, absb, link };
    let mut succ = BTreeSet::new();
    let mut dynamic = false;
    let body = l.emit(0, &BTreeSet::new(), &mut succ, &mut dynamic)?;
    Ok(Insn { off, txt: x.txt.clone(), uniq, body, succ, dynamic })
}

impl L<'_> {
    fn rd(&self, v: &Vn) -> Res<Expr> {
        if v.size > 8 {
            return Err(format!("{:#x}: varnode of {} bytes", self.pc, v.size));
        }
        match v.sp {
            Sp::Const => Ok(Expr::Const(v.off & crate::ops::mask(v.size))),
            Sp::Unique => {
                // a read of part of a wider unique (mtocrf reads byte 7 of an 8-byte one): as for registers
                let (o, s) = self.ucover(v).unwrap_or((v.off, v.size));
                let t = Expr::Var(Var::Tmp(o));
                if o == v.off && s == v.size {
                    Ok(t)
                } else {
                    Ok(Expr::Op(Opk::RegRd(8 * (o + s - v.off - v.size), v.size), vec![t]))
                }
            }
            Sp::Reg => {
                let (n, o, s) = creg(self.p, v.off, v.size)?;
                let r = Expr::Var(Var::Reg(n));
                if o == v.off && s == v.size {
                    Ok(r)
                } else {
                    Ok(Expr::Op(Opk::RegRd(8 * (o + s - v.off - v.size), v.size), vec![r]))
                }
            }
            Sp::Ram => Err(format!("{:#x}: read of space ram", self.pc)),
        }
    }

    /// the unique written by this instruction that holds `v`: the same varnode if written, else the
    /// one containing it
    fn ucover(&self, v: &Vn) -> Option<(u64, u64)> {
        let outs: Vec<(u64, u64)> = self.ops.iter().filter_map(|o| o.out.as_ref()).filter(|o| o.sp == Sp::Unique).map(|o| (o.off, o.size)).collect();
        if outs.contains(&(v.off, v.size)) {
            return Some((v.off, v.size));
        }
        outs.into_iter().find(|&(o, s)| o <= v.off && v.off + v.size <= o + s)
    }

    fn wr(&self, v: &Vn, e: Expr) -> Res<Stmt> {
        if v.size > 8 {
            return Err(format!("{:#x}: varnode of {} bytes", self.pc, v.size));
        }
        match v.sp {
            Sp::Unique => Ok(Stmt::Set(Var::Tmp(v.off), e)),
            Sp::Reg => {
                let (n, o, s) = creg(self.p, v.off, v.size)?;
                if o == v.off && s == v.size {
                    Ok(Stmt::Set(Var::Reg(n), e))
                } else {
                    let r = Expr::Var(Var::Reg(n.clone()));
                    Ok(Stmt::Set(Var::Reg(n), Expr::Op(Opk::RegWr(s, 8 * (o + s - v.off - v.size), v.size), vec![r, e])))
                }
            }
            _ => Err(format!("{:#x}: write to space {:?}", self.pc, v.sp)),
        }
    }

    fn branch_ea(&self, t: &Vn) -> Res<u64> {
        if t.sp != Sp::Ram {
            return Err(format!("{:#x}: branch target in space {:?}", self.pc, t.sp));
        }
        Ok(if self.absb { t.off } else { (self.pc & !0xffff_ffff) | t.off })
    }

    /// the ops from i on; `written`: the uniques written before on this path
    fn emit(&self, mut i: usize, written: &BTreeSet<u64>, succ: &mut BTreeSet<u64>, dynamic: &mut bool) -> Res<Vec<Stmt>> {
        let pc = self.pc;
        let mut written = written.clone();
        let mut out = vec![];
        let fall = pc.wrapping_add(self.p.insns[&self.off].len);
        while i < self.ops.len() {
            let o = &self.ops[i];
            let (opc, ins) = (o.opc.as_str(), &o.ins);
            let unread = |v: &Vn| v.sp == Sp::Unique && !self.ucover(v).is_some_and(|(o, _)| written.contains(&o));
            let checked: Vec<&Vn> = match opc {
                "LOAD" => vec![&ins[1]],
                "STORE" => vec![&ins[1], &ins[2]],
                _ => ins.iter().collect(),
            };
            if checked.into_iter().any(unread) {
                return Err(format!("{pc:#x} op {i}: unique read before written"));
            }
            if opc == "CBRANCH" || opc == "BRANCH" {
                let t = &ins[0];
                let taken = if t.sp == Sp::Const {
                    let j = i as i64 + t.off as i64;
                    if j <= i as i64 {
                        return Err(format!("{pc:#x}: backward branch inside an instruction"));
                    }
                    self.emit(j as usize, &written, succ, dynamic)?
                } else {
                    let tea = self.branch_ea(t)?;
                    let inside = self.r.ranges.iter().any(|&(lo, hi)| ea_of(lo) <= tea && tea <= ea_of(hi));
                    let tail = if inside { None } else { self.contracts.values().find(|c| c.entry == tea && self.r.calls.contains(&c.name)) };
                    if self.r.stops.iter().any(|&s| ea_of(s) == tea) {
                        vec![Stmt::Jump(Target::Stop)]
                    } else if let Some(c) = tail {
                        // a tail call (`b` to a callee's entry, outside the routine): the callee
                        // returns through LR, which is this routine's return address: a call
                        // with ret = LR, then this routine's computed return through LR
                        *dynamic = true;
                        vec![Stmt::Call(c.name.clone()), Stmt::Jump(Target::Dyn(Expr::Var(Var::Reg("LR".into()))))]
                    } else {
                        succ.insert(tea);
                        vec![Stmt::Jump(Target::Ea(tea))]
                    }
                };
                if opc == "BRANCH" {
                    out.extend(taken);
                    return Ok(out);
                }
                let cond = self.rd(&ins[1])?;
                let rest = self.emit(i + 1, &written, succ, dynamic)?;
                out.push(Stmt::If(cond, taken, rest));
                return Ok(out);
            }
            let inl = self.r.inl.iter().find(|r| r.0 <= self.off && self.off <= r.1);
            if opc == "RETURN" {
                if let Some(&(_, _, rt)) = inl {
                    let rt = ea_of(rt);
                    succ.insert(rt);
                    out.push(Stmt::Jump(Target::InlRet(self.rd(&ins[0])?, rt)));
                    return Ok(out);
                }
            }
            if opc == "RETURN" && self.r.vector {
                // a vector's only return is rfid (user operation 63, then RETURN SRR0): the exit
                if !self.ops[..i].iter().any(|o| o.opc == "CALLOTHER" && o.ins[0].off == USEROP_RFID) {
                    return Err(format!("{:#x}: a vector returns only by rfid", self.pc));
                }
                out.push(Stmt::Jump(Target::Exit));
                return Ok(out);
            }
            if opc == "BRANCHIND" {
                if let Some(ts) = self.r.jumps.get(&self.off) {
                    for &t in ts {
                        succ.insert(ea_of(t));
                    }
                    out.push(Stmt::Jump(Target::Table(self.rd(&ins[0])?, ts.iter().map(|&t| ea_of(t)).collect())));
                    return Ok(out);
                }
            }
            if opc == "RETURN" || opc == "BRANCHIND" {
                if self.r.vector {
                    return Err(format!("{pc:#x}: a computed jump in a vector needs `jumps`"));
                }
                *dynamic = true;
                out.push(Stmt::Jump(Target::Dyn(self.rd(&ins[0])?)));
                return Ok(out);
            }
            if opc == "CALL" || opc == "CALLIND" {
                out.extend(self.call(ins, fall, succ)?);
                return Ok(out);
            }
            out.extend(self.op(i, o)?);
            if let Some(v) = &o.out {
                if v.sp == Sp::Unique {
                    written.insert(v.off);
                }
            }
            i += 1;
        }
        succ.insert(fall);
        out.push(Stmt::Jump(Target::Ea(fall)));
        Ok(out)
    }

    fn op(&self, i: usize, o: &Op) -> Res<Vec<Stmt>> {
        let pc = self.pc;
        let ins = &o.ins;
        let osz = o.out.as_ref().map(|v| v.size).unwrap_or(0);
        let w = |e: Expr| -> Res<Vec<Stmt>> { Ok(vec![self.wr(o.out.as_ref().ok_or(format!("{pc:#x}: no output"))?, e)?]) };
        let un = |k: Opk, a: Expr| Expr::Op(k, vec![a]);
        let bi = |k: Opk, a: Expr, b: Expr| Expr::Op(k, vec![a, b]);
        match o.opc.as_str() {
            "COPY" => {
                if self.link == Some(i) {
                    // the relocated link value
                    return w(Expr::Const((pc & !0xffff_ffff) | ins[0].off));
                }
                w(un(Opk::Trunc(osz), self.rd(&ins[0])?))
            }
            "LOAD" => match ins[0].off {
                SPACE_RAM => {
                    if ![1, 2, 4, 8].contains(&osz) {
                        return Err(format!("{pc:#x}: load of {osz} bytes"));
                    }
                    let dst = match self.wr(o.out.as_ref().unwrap(), Expr::Const(0))? {
                        Stmt::Set(v, Expr::Const(_)) => v,
                        _ => return Err(format!("{pc:#x}: load into a part of a register")),
                    };
                    Ok(vec![Stmt::Load { dst, n: osz, ea: self.rd(&ins[1])?, acc: Access::Plain }])
                }
                SPACE_CONST => w(un(Opk::Trunc(osz), self.rd(&ins[1])?)),
                sp => Err(format!("{pc:#x}: load from space {sp}")),
            },
            "STORE" => {
                if ins[0].off != SPACE_RAM {
                    return Err(format!("{pc:#x}: store to space {}", ins[0].off));
                }
                let n = ins[2].size;
                if ![1, 2, 4, 8].contains(&n) {
                    return Err(format!("{pc:#x}: store of {n} bytes"));
                }
                Ok(vec![Stmt::Store { n, ea: self.rd(&ins[1])?, v: self.rd(&ins[2])?, acc: Access::Plain }])
            }
            "CALLOTHER" => {
                let idx = ins[0].off;
                if NOOP_USEROPS.contains(&idx) {
                    Ok(vec![Stmt::Noop(idx)])
                } else if idx == USEROP_STWCX {
                    w(un(Opk::Trunc(osz), self.rd(&ins[1])?))
                } else if idx == USEROP_RFID && self.r.vector {
                    // MSR := rfid(MSR, SRR1), then the exit: MSR is not an output of a vector
                    Ok(vec![Stmt::Noop(idx)])
                } else if idx == USEROP_DCBZL {
                    Ok(vec![Stmt::Zero(self.rd(&ins[1])?)])
                } else {
                    Ok(vec![Stmt::Unmodelled(idx)])
                }
            }
            opc => {
                let sa = ins[0].size;
                let a = self.rd(&ins[0])?;
                let unop = match opc {
                    "INT_ZEXT" => Some(Opk::ZExt(sa, osz)),
                    "INT_SEXT" => Some(Opk::SExt(sa, osz)),
                    "INT_2COMP" => Some(Opk::TwoComp(osz)),
                    "INT_NEGATE" => Some(Opk::Negate(osz)),
                    "LZCOUNT" => Some(Opk::LzCount(sa)),
                    "BOOL_NEGATE" => Some(Opk::BoolNegate),
                    _ => None,
                };
                if let Some(k) = unop {
                    return w(un(k, a));
                }
                let b = self.rd(&ins[1])?;
                let k = match opc {
                    "INT_EQUAL" => Opk::Cmp("==", sa),
                    "INT_NOTEQUAL" => Opk::Cmp("!=", sa),
                    "INT_LESS" => Opk::Cmp("<", sa),
                    "INT_SLESS" => Opk::SLess(sa),
                    "INT_CARRY" => Opk::Carry(sa),
                    "INT_ADD" => Opk::Bin("+", osz),
                    "INT_SUB" => Opk::Bin("-", osz),
                    "INT_MULT" => Opk::Bin("*", osz),
                    "INT_XOR" => Opk::Bin("^", osz),
                    "INT_AND" => Opk::Bin("&", osz),
                    "INT_OR" => Opk::Bin("|", osz),
                    "INT_DIV" => {
                        let mut v = vec![Stmt::NonZero(b.clone(), osz)];
                        v.extend(w(bi(Opk::Div(osz), a, b))?);
                        return Ok(v);
                    }
                    // Lean: the value is read at its own size and cast to the output's
                    "INT_LEFT" => return w(bi(Opk::Shift("<<", osz), un(Opk::Trunc(osz), a), b)),
                    "INT_RIGHT" => return w(bi(Opk::Shift(">>", osz), un(Opk::Trunc(osz), a), b)),
                    "INT_SRIGHT" => return w(bi(Opk::SRight(osz), un(Opk::Trunc(osz), a), b)),
                    "BOOL_AND" => Opk::BoolBin("&"),
                    "BOOL_OR" => Opk::BoolBin("|"),
                    "SUBPIECE" => {
                        if ins[1].sp != Sp::Const {
                            return Err(format!("{pc:#x}: SUBPIECE amount not constant"));
                        }
                        return w(un(Opk::SubPiece(sa, ins[1].off, osz), a));
                    }
                    _ => return Err(format!("{pc:#x}: unsupported op {opc}")),
                };
                w(bi(k, a, b))
            }
        }
    }

    fn call(&self, ins: &[Vn], fall: u64, succ: &mut BTreeSet<u64>) -> Res<Vec<Stmt>> {
        let pc = self.pc;
        let t = &ins[0];
        if t.sp != Sp::Ram {
            // a table call: the target is one of the table's words, called by the contract
            let tc = self.r.table_calls.get(&self.off).ok_or(format!("{pc:#x}: indirect call (add `calls table`)"))?;
            if self.link.is_none() {
                return Err(format!("{pc:#x}: a table call must link (blrl, bctrl)"));
            }
            succ.insert(fall);
            return Ok(vec![
                Stmt::Member(self.rd(t)?, format!("{}_T{:x}In", self.r.name, self.off), tc.words.clone()),
                Stmt::Call(tc.contract.clone()),
                Stmt::Jump(Target::AfterCall(fall)),
            ]);
        }
        let tea = if self.absb { t.off } else { (pc & !0xffff_ffff) | t.off };
        if self.r.inl.iter().any(|r| ea_of(r.0) == tea) {
            // a call into inlined code: a jump
            succ.insert(tea);
            return Ok(vec![Stmt::Jump(Target::Ea(tea))]);
        }
        if self.r.stops.iter().any(|&s| ea_of(s) == tea) {
            // a call to the panic (`stops`): it does not return (SPEC §1)
            return Ok(vec![Stmt::Jump(Target::Stop)]);
        }
        // the contract this routine calls at that entry (several may share it, e.g. a handler and a helper)
        // (`callas PC NAME` picks one at a call site: a routine calling memcpy into its frame and
        // into owned cells)
        let callee = match self.r.callas.get(&(pc & 0xffff_ffff)) {
            Some(n) => self.contracts.get(n).filter(|c| c.entry == tea),
            None => self.contracts.values().find(|c| c.entry == tea && self.r.calls.contains(&c.name)),
        };
        match callee {
            Some(c) if self.r.calls.contains(&c.name) => {
                succ.insert(fall);
                Ok(vec![Stmt::Call(c.name.clone()), Stmt::Jump(Target::AfterCall(fall))])
            }
            _ => Err(format!("{pc:#x}: call to {tea:#x} without a contract (add `calls`)")),
        }
    }
}
