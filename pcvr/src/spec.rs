//! .pcvs spec files: `routine NAME @ ENTRY` blocks with `range LO HI`, `modifies`, `requires`,
//! `hole LO, LEN`, `frame F`, `writes D, N`, `ensures`, `calls`, `saves`, `reveal`, `hint`,
//! `carry`, `inline`, `ghost`, `vector`, `jumps PC T1 T2 ...`, `check PC EXPR`; `loop ADDR` blocks with `invariant` and `ghost`. Expressions are
//! Dafny; in requires/hole a register name means its entry value; `X_0` is X at the entry.
//! Lifted stack slots are named `sl_mK` (offset -K from the entry r1) or `sl_pK`.
use std::collections::BTreeMap;

use crate::pcode::Res;

#[derive(Default, Clone)]
pub struct Loop {
    pub inv: Vec<String>,
    pub ghost: Option<String>,
}

#[derive(Default, Clone)]
pub struct Routine {
    pub name: String,
    pub file: String,
    pub entry: u64,
    pub ranges: Vec<(u64, u64)>,
    pub modifies: Vec<String>,
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
    pub hole: Option<(String, String)>,
    pub frame: Option<String>,
    pub saves: Vec<String>,
    pub writes: Option<(String, String)>,
    pub reveal: Vec<String>,
    pub loops: BTreeMap<u64, Loop>,
    pub calls: Vec<String>,
    pub ghost: Option<String>,
    pub hints: BTreeMap<u64, Vec<String>>,
    /// (lo, hi, ret): shared code [lo, hi] entered by a call from one site, returning to ret
    pub inl: Vec<(u64, u64, u64)>,
    /// an interrupt vector: no ret, `rfid` is the exit (doc/pcvr-design.md, Interrupt vectors)
    pub vector: bool,
    /// the targets of the computed jump at each PC
    pub jumps: BTreeMap<u64, Vec<u64>>,
}

pub fn hex(s: &str) -> Res<u64> {
    u64::from_str_radix(s.trim().trim_start_matches("0x").replace('_', "").as_str(), 16)
        .map_err(|e| format!("bad hex {s}: {e}"))
}

fn words(s: &str) -> Vec<String> {
    s.replace(',', " ").split_whitespace().map(String::from).collect()
}

fn pair(s: &str) -> Res<(String, String)> {
    match s.split_once(',') {
        Some((a, b)) => Ok((a.trim().to_string(), b.trim().to_string())),
        None => Err(format!("expected `A, B`: {s}")),
    }
}

/// the identifiers of a Dafny expression (not after `.`, not inside numbers)
pub fn idents(e: &str) -> Vec<String> {
    let mut out = vec![];
    subst(e, |w| {
        out.push(w.to_string());
        None
    });
    out
}

/// rewrite the identifiers of a Dafny expression: those not after `.` and not inside a number or
/// another word (the regex `(?<![.\w])[A-Za-z_]\w*` of pcv.py); `f` returns the replacement
pub fn subst(e: &str, mut f: impl FnMut(&str) -> Option<String>) -> String {
    let b = e.as_bytes();
    let word = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let mut out = String::new();
    let mut i = 0;
    while i < b.len() {
        if word(b[i]) {
            let j = (i..b.len()).find(|&j| !word(b[j])).unwrap_or(b.len());
            let w = &e[i..j];
            let ident = !b[i].is_ascii_digit() && (i == 0 || b[i - 1] != b'.');
            match if ident { f(w) } else { None } {
                Some(r) => out.push_str(&r),
                None => out.push_str(w),
            }
            i = j;
        } else {
            let j = (i..b.len()).find(|&j| word(b[j])).unwrap_or(b.len());
            out.push_str(&e[i..j]);
            i = j;
        }
    }
    out
}

pub fn parse(path: &str) -> Res<Vec<Routine>> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let mut rs: Vec<Routine> = vec![];
    let mut cur_loop: Option<u64> = None;
    for (ln, raw) in text.lines().enumerate() {
        let line = raw.split('#').next().unwrap().trim_end();
        if line.trim().is_empty() {
            continue;
        }
        let (kw, rest) = line.trim().split_once(char::is_whitespace).unwrap_or((line.trim(), ""));
        let rest = rest.trim();
        let at = format!("{path}:{}", ln + 1);
        // specs are trusted text inside the generated code: no way to assume facts from them
        if idents(rest).iter().any(|w| w == "assume" || w == "axiom" || w == "expect") {
            return Err(format!("{at}: `assume`, `{{:axiom}}` and `expect` are not allowed in specs"));
        }
        if kw == "routine" {
            let (n, e) = rest.split_once('@').ok_or(format!("{at}: routine NAME @ ENTRY"))?;
            rs.push(Routine { name: n.trim().to_string(), file: path.to_string(), entry: hex(e)?, ..Default::default() });
            cur_loop = None;
            continue;
        }
        let r = rs.last_mut().ok_or(format!("{at}: {kw} outside a routine"))?;
        match kw {
            "range" => {
                let w = words(rest);
                r.ranges.push((hex(&w[0])?, hex(&w[1])?));
            }
            "modifies" => r.modifies.extend(words(rest)),
            "requires" => r.requires.push(rest.to_string()),
            "ensures" => r.ensures.push(rest.to_string()),
            "hole" => r.hole = Some(pair(rest)?),
            "frame" => {
                r.frame = Some(rest.to_string());
                r.hole = Some((format!("RealAddr(r1 - {rest})"), rest.to_string()));
            }
            "writes" => {
                let (d, n) = pair(rest)?;
                r.hole = Some((format!("RealAddr({d})"), n.clone()));
                r.requires.push(format!("RangeFree(h1, {d}, {n}) && {n} < 0x1_0000_0000"));
                r.writes = Some((d, n));
            }
            "hint" => {
                let (a, stmt) = rest.split_once(char::is_whitespace).ok_or(format!("{at}: hint ADDR STMT"))?;
                r.hints.entry(hex(a)?).or_default().push(stmt.trim().to_string());
            }
            "reveal" => r.reveal.extend(words(rest)),
            "saves" => r.saves.extend(words(rest)),
            "carry" => {
                let mut it = rest.splitn(3, char::is_whitespace);
                let (lo, hi, e) = (hex(it.next().unwrap())?, hex(it.next().unwrap_or(""))?, it.next().unwrap_or("").trim());
                for a in (lo..hi).step_by(4) {
                    r.hints.entry(a).or_default().push(format!("assert {e};"));
                }
            }
            "inline" => {
                let w = words(rest);
                let (lo, hi, rt) = (hex(&w[0])?, hex(&w[1])?, hex(&w[2])?);
                r.inl.push((lo, hi, rt));
                r.ranges.push((lo, hi));
            }
            "vector" => r.vector = true,
            "jumps" => {
                let w = words(rest);
                let ts = w[1..].iter().map(|t| hex(t)).collect::<Res<Vec<u64>>>()?;
                if ts.is_empty() {
                    return Err(format!("{at}: jumps PC T1 T2 ..."));
                }
                r.jumps.insert(hex(&w[0])?, ts);
            }
            "check" => {
                // part of the statement (not a hint): an assertion at the start of the instruction
                let (a, e) = rest.split_once(char::is_whitespace).ok_or(format!("{at}: check ADDR EXPR"))?;
                r.hints.entry(hex(a)?).or_default().push(format!("assert {};  // check", e.trim()));
            }
            "slots" => return Err(format!("{at}: `slots` is gone: with `frame`, stack slots are lifted to variables (sl_mK)")),
            "calls" => r.calls.extend(words(rest)),
            "loop" => {
                let a = hex(rest)?;
                r.loops.entry(a).or_default();
                cur_loop = Some(a);
            }
            "invariant" => {
                let a = cur_loop.ok_or(format!("{at}: invariant outside a loop"))?;
                r.loops.get_mut(&a).unwrap().inv.push(rest.to_string());
            }
            "ghost" => match cur_loop {
                Some(a) => r.loops.get_mut(&a).unwrap().ghost = Some(rest.to_string()),
                None => r.ghost = Some(rest.to_string()),
            },
            _ => return Err(format!("{at}: unknown keyword {kw}")),
        }
    }
    Ok(rs)
}
