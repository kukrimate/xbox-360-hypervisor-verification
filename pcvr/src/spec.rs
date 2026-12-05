//! .pcvs spec files: `routine NAME @ ENTRY` blocks with `range LO HI`, `modifies`, `requires`,
//! `hole LO, LEN`, `frame F`, `writes D, N`, `ensures`, `calls`, `saves`, `reveal`, `hint`,
//! `carry`, `inline`, `ghost`, `vector`, `rely thread`, `jumps PC T1 T2 ...`, `check PC EXPR`,
//! `stops PC ...`, `havoc PC ...`, `buffer K N`, `stackargs K N`, `calls table PC CONTRACT BASE COUNT`, `implements CONTRACT`; `loop ADDR` and `cut ADDR` blocks
//! with `invariant` and `ghost`. `contract NAME` blocks declare a call contract without code
//! (`reads`, `modifies`, `saves`, `requires`, `hole`, `ensures`, `ghost`); `contract NAME @ ENTRY`
//! also makes it the assumed routine at ENTRY (A11), called by contract there. Expressions are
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
    /// an assumed contract's second hole (`hole2 LO, LEN`, doc/pcvr-design.md §11)
    pub hole2: Option<(String, String)>,
    /// `loadfacts`: frame stores state the value they store (StoreLoad, StoreLoadFrame), for a
    /// routine that reads memory again across them (as a `stackargs` caller does)
    pub loadfacts: bool,
    /// `isolate`: each assertion of the routine is its own verification condition
    /// (`{:isolate_assertions}`), for a routine whose batches of cheap goals time out together
    pub isolate: bool,
    /// `stack2`: an assumed contract's hole2 lies in its caller's stack (its requires say so)
    pub stack2: bool,
    /// `keepst`: the routine keeps the T count (TKeep, a postcondition and, for a routine, a loop
    /// invariant; doc/pcvr-design.md §16)
    pub keepst: bool,
    /// `keep K SZ AT [TO]`: the frame cell [r1_0 - K, + SZ) keeps, after AT (and before the
    /// instruction TO), the value it has at AT (doc/pcvr-design.md §15); AT's hint `kpI := mem;`
    /// captures the memory
    pub keeps: Vec<(u64, u64, u64, u64)>,
    /// `callas PC NAME`: the contract of the call at PC, among several with the same entry
    pub callas: BTreeMap<u64, String>,
    pub frame: Option<String>,
    pub saves: Vec<String>,
    pub writes: Option<(String, String)>,
    pub reveal: Vec<String>,
    pub loops: BTreeMap<u64, Loop>,
    /// cut points (doc/pcvr-design.md §20): the code from each is a Dafny method of its own; its
    /// `invariant`s (in `loops`) are part of that method's precondition
    pub cuts: Vec<u64>,
    pub calls: Vec<String>,
    pub ghost: Option<String>,
    pub hints: BTreeMap<u64, Vec<String>>,
    /// (lo, hi, ret): shared code [lo, hi] entered by a call from one site, returning to ret
    pub inl: Vec<(u64, u64, u64)>,
    /// an interrupt vector: no ret, `rfid` is the exit (doc/pcvr-design.md, Interrupt vectors)
    pub vector: bool,
    /// the targets of the computed jump at each PC
    pub jumps: BTreeMap<u64, Vec<u64>>,
    /// a `contract` block: a call contract without code (doc/pcvr-design.md, Syscalls)
    pub contract: bool,
    /// the registers a contract's callers pass (its parameters, with those its text mentions)
    pub reads: Vec<String>,
    /// the contract this routine implements: its header is the contract's
    pub implements: Option<String>,
    /// a vector under this thread's rely (Env), with calls and a hole (doc/pcvr-design.md, Syscalls)
    pub rely_thread: bool,
    /// the panic and other stops: a jump there ends the path, with no obligation (SPEC §1)
    pub stops: Vec<u64>,
    /// loads whose value is left arbitrary (no frame check): `havoc PC ...`
    pub havoc: Vec<u64>,
    /// stores to a cell of J, JR or JS (`vstore PC`): checked by value (StoreV), not by StoreOK
    pub vstores: Vec<u64>,
    /// frame buffers whose address escapes to callees: `buffer K N`, the bytes [entry r1 + K,
    /// + N) (K < 0) are never lifted; with one, store-only slots are not lifted either and the
    /// frame checks cover only the lifted slots (doc/pcvr-design.md, Syscalls §9)
    pub buffers: Vec<(i64, u64)>,
    /// a contract's stack arguments: `stackargs K N`, the bytes [r1 + K, + N) at the call, which its
    /// `requires` may read as `Load(mem, RealAddr(r1 + C), W)` (doc/pcvr-design.md, Syscalls)
    pub stackargs: Option<(u64, u64)>,
    /// table calls: at PC, a call by CONTRACT to a word of the table at BASE (COUNT words); the
    /// words are read from hv.bin by main.rs
    pub table_calls: BTreeMap<u64, TableCall>,
    /// data tables of the image: `table NAME BASE COUNT` defines NAME(m), the COUNT words at EA
    /// BASE as in hv.bin (read by main.rs), and NAMEKept: Kept keeps them (they must be Stable)
    pub tables: Vec<TableCall>,
}

#[derive(Default, Clone)]
pub struct TableCall {
    pub contract: String,
    pub base: u64,
    pub count: u64,
    pub words: Vec<u64>,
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
        if kw == "contract" {
            // `contract NAME`, or `contract NAME @ ENTRY`: an assumed routine, called by contract at ENTRY
            let (n, e) = match rest.split_once('@') {
                Some((n, e)) => (n.trim(), hex(e)?),
                None => (rest, 0),
            };
            rs.push(Routine { name: n.to_string(), file: path.to_string(), entry: e, contract: true, ..Default::default() });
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
            "hole2" => r.hole2 = Some(pair(rest)?),
            "loadfacts" => r.loadfacts = true,
            "isolate" => r.isolate = true,
            "stack2" => r.stack2 = true,
            "keepst" => {
                r.keepst = true;
                r.reveal.push("TKeep".into());
            }
            "callas" => {
                let w = words(rest);
                if w.len() != 2 {
                    return Err(format!("{at}: callas PC NAME"));
                }
                r.callas.insert(hex(&w[0])?, w[1].clone());
            }
            "keep" => {
                let w = words(rest);
                if w.len() != 3 && w.len() != 4 {
                    return Err(format!("{at}: keep K SZ AT [TO]"));
                }
                let (k, sz, a) = (hex(&w[0])?, hex(&w[1])?, hex(&w[2])?);
                let to = if w.len() == 4 { hex(&w[3])? } else { u64::MAX };
                if sz != 4 && sz != 8 {
                    return Err(format!("{at}: keep: SZ is 4 or 8"));
                }
                r.hints.entry(a).or_default().insert(0, format!("kp{} := mem;", r.keeps.len()));
                r.keeps.push((k, sz, a, to));
            }
            "frame" => {
                r.frame = Some(rest.to_string());
                r.hole = Some((format!("RealAddr(r1 - {rest})"), rest.to_string()));
            }
            "writes" => {
                let (d, n) = pair(rest)?;
                r.hole = Some((format!("RealAddr({d})"), n.clone()));
                // free memory, or cells of a lock the caller holds (RangeOK, platform/Hv.dfy)
                r.requires.push(format!("RangeOK(h1, own, {d}, {n}) && {n} < 0x1_0000_0000"));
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
            "rely" if rest == "thread" => r.rely_thread = true,
            "reads" => r.reads.extend(words(rest)),
            "implements" => r.implements = Some(rest.to_string()),
            "stops" => {
                for w in words(rest) {
                    r.stops.push(hex(&w)?);
                }
            }
            "buffer" => {
                let w = words(rest);
                let k = w.first().ok_or("buffer K N")?;
                let k = match k.strip_prefix('-') {
                    Some(m) => -(hex(m)? as i64),
                    None => hex(k)? as i64,
                };
                r.buffers.push((k, hex(w.get(1).ok_or("buffer K N")?)?));
            }
            "stackargs" => {
                let w = words(rest);
                r.stackargs = Some((hex(w.first().ok_or("stackargs K N")?)?, hex(w.get(1).ok_or("stackargs K N")?)?));
            }
            "havoc" => {
                for w in words(rest) {
                    r.havoc.push(hex(&w)?);
                }
            }
            "vstore" => {
                for w in words(rest) {
                    r.vstores.push(hex(&w)?);
                }
            }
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
            "calls" if rest.starts_with("table") => {
                let w = words(&rest["table".len()..]);
                if w.len() != 4 {
                    return Err(format!("{at}: calls table PC CONTRACT BASE COUNT"));
                }
                let tc = TableCall { contract: w[1].clone(), base: hex(&w[2])?, count: hex(&w[3])?, words: vec![] };
                r.calls.push(w[1].clone());
                r.table_calls.insert(hex(&w[0])?, tc);
            }
            "calls" => r.calls.extend(words(rest)),
            "table" => {
                let w = words(rest);
                if w.len() != 3 {
                    return Err(format!("{at}: table NAME BASE COUNT"));
                }
                r.tables.push(TableCall { contract: w[0].clone(), base: hex(&w[1])?, count: hex(&w[2])?, words: vec![] });
            }
            "loop" => {
                let a = hex(rest)?;
                r.loops.entry(a).or_default();
                cur_loop = Some(a);
            }
            "cut" => {
                let a = hex(rest)?;
                r.loops.entry(a).or_default();
                r.cuts.push(a);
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
