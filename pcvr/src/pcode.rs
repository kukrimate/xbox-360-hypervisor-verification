//! Ghidra raw P-code of hv.bin (pcode.json): instructions keyed by image offset, and the register
//! file folded into canonical (non-overlapping) registers.
use std::collections::BTreeMap;

use serde_json::Value;

pub type Res<T> = Result<T, String>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sp {
    Const,
    Unique,
    Reg,
    Ram,
}

#[derive(Clone, Debug)]
pub struct Vn {
    pub sp: Sp,
    pub off: u64,
    pub size: u64,
}

#[derive(Clone, Debug)]
pub struct Op {
    pub opc: String,
    pub out: Option<Vn>,
    pub ins: Vec<Vn>,
}

pub struct Insn {
    pub len: u64,
    pub txt: String,
    pub pcode: Vec<Op>,
}

pub struct Program {
    pub insns: BTreeMap<u64, Insn>,
    /// (offset, size, name), sorted, non-overlapping
    pub canon: Vec<(u64, u64, String)>,
    /// every register name: (offset, size)
    pub regs: BTreeMap<String, (u64, u64)>,
}

/// code at image offset `off` (64 KB page k) runs at EA (2k) << 32 | off (Hv/Program.lean)
pub fn ea_of(off: u64) -> u64 {
    ((off >> 16) * 2 << 32) + off
}

fn num(v: &Value) -> Res<u64> {
    v.as_u64().or_else(|| v.as_i64().map(|x| x as u64)).ok_or(format!("not a number: {v}"))
}

fn vn(v: &Value) -> Res<Vn> {
    let a = v.as_array().ok_or("varnode is not a list")?;
    let sp = match a[0].as_str().unwrap_or("") {
        "const" => Sp::Const,
        "unique" => Sp::Unique,
        "register" => Sp::Reg,
        "ram" => Sp::Ram,
        s => return Err(format!("unknown space {s}")),
    };
    Ok(Vn { sp, off: num(&a[1])?, size: num(&a[2])? })
}

pub fn load(path: &str) -> Res<Program> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let j: Value = serde_json::from_str(&text).map_err(|e| format!("{path}: {e}"))?;
    let mut regs = BTreeMap::new();
    for (n, v) in j["regs"].as_object().ok_or("no regs")? {
        regs.insert(n.clone(), (num(&v[0])?, num(&v[1])?));
    }
    let mut rs: Vec<(u64, u64, String)> = regs.iter().map(|(n, &(o, s))| (o, s, n.clone())).collect();
    rs.sort_by(|a, b| (a.0, std::cmp::Reverse(a.1)).cmp(&(b.0, std::cmp::Reverse(b.1))));
    let mut canon: Vec<(u64, u64, String)> = vec![];
    for (o, s, n) in rs {
        if let Some((co, cs, _)) = canon.last() {
            if o < co + cs {
                if o + s > co + cs {
                    return Err(format!("register {n} overlaps two canonical registers"));
                }
                continue;
            }
        }
        canon.push((o, s, n));
    }
    let mut insns = BTreeMap::new();
    for (k, v) in j["insns"].as_object().ok_or("no insns")? {
        let off = crate::spec::hex(k)?;
        let mut pcode = vec![];
        for o in v["pcode"].as_array().ok_or("no pcode")? {
            let out = if o[1].is_null() { None } else { Some(vn(&o[1])?) };
            let ins = o[2].as_array().ok_or("no inputs")?.iter().map(vn).collect::<Res<Vec<_>>>()?;
            pcode.push(Op { opc: o[0].as_str().unwrap_or("").to_string(), out, ins });
        }
        insns.insert(off, Insn { len: num(&v["len"])?, txt: v["txt"].as_str().unwrap_or("").to_string(), pcode });
    }
    Ok(Program { insns, canon, regs })
}
