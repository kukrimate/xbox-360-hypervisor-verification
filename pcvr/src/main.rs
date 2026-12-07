//! pcvr: translate Ghidra raw P-code of hv.bin routines into annotated Dafny (doc/pcvr-design.md).
//!
//!     pcvr [-o DIR] [--segments [--isolate] [--split]] [--no-lift] [--difftest N] [--pcode FILE] specs/A.pcvs ...
//!
//! --difftest N: run each routine's flat, SSA and optimized forms on N random inputs and compare
//! their traces (interp.rs); a mismatch is an error. With PCVR_FRONTIER set, it also prints the
//! branches whose one side no run took (the coverage frontier).
//!
//! Default: structured output (SSA, optimized, while loops). --segments: the cut-point segment
//! emitter of stage 1 (legacy.rs).
//!
//! Specs are translated in order; a routine may call (by contract) those translated before it.
mod bb;
mod cutplace;
mod emit;
mod interp;
mod ir;
mod legacy;
mod opt;
mod ssa;
mod structure;
mod lift;
mod ops;
mod pcode;
mod slots;
mod spec;
mod stack;

use std::collections::{BTreeMap, BTreeSet};

fn run() -> pcode::Res<()> {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let mut take = |flag: &str| -> bool {
        let had = args.iter().any(|a| a == flag);
        args.retain(|a| a != flag);
        had
    };
    let segments = take("--segments");
    let opts = legacy::Opts { iso: take("--isolate"), split: take("--split") };
    let lift_slots = !take("--no-lift");
    let mut opt = |flag: &str, dflt: String| -> String {
        match args.iter().position(|a| a == flag) {
            Some(i) => {
                let v = args[i + 1].clone();
                args.drain(i..i + 2);
                v
            }
            None => dflt,
        }
    };
    let out = opt("-o", "gen".into());
    let difftest: u64 = opt("--difftest", "0".into()).parse().map_err(|_| "--difftest takes a number".to_string())?;
    let pcode_path = opt("--pcode", format!("{}/../data/pcode.json", env!("CARGO_MANIFEST_DIR")));
    let image_path = opt("--image", format!("{}/../hv.bin", env!("CARGO_MANIFEST_DIR")));
    let prog = pcode::load(&pcode_path)?;
    let image = std::fs::read(&image_path).map_err(|e| format!("{image_path}: {e}"))?;
    let mut specs: BTreeMap<String, spec::Routine> = BTreeMap::new();
    std::fs::create_dir_all(&out).map_err(|e| e.to_string())?;
    let mut contracts: BTreeMap<String, ir::Contract> = BTreeMap::new();
    // for the coverage of table calls: (routine, pc, contract, words), and each contract's implementers
    let mut tables: Vec<(String, u64, String, Vec<u64>)> = vec![];
    let mut impls: BTreeMap<String, BTreeSet<u64>> = BTreeMap::new();
    // the data tables (`table NAME BASE COUNT`): constants of the image, so one definition each in
    // Tables.dfy, which every generated file includes; a name in several specs is the same table
    let mut data: BTreeMap<String, spec::TableCall> = BTreeMap::new();
    for path in &args {
        for mut r in spec::parse(path)? {
            for t in r.tables.iter_mut() {
                t.words = table_words(&image, t.base, t.count)?;
                match data.get(&t.contract) {
                    Some(o) if o.base != t.base || o.count != t.count => {
                        return Err(format!("{}: table {} at 0x{:x} ({} words) is already 0x{:x} ({} words)", r.name, t.contract, t.base, t.count, o.base, o.count));
                    }
                    Some(_) => {}
                    None => {
                        data.insert(t.contract.clone(), t.clone());
                    }
                }
            }
            if r.contract {
                let (text, c) = emit::gen_contract(&prog, &r)?;
                let file = format!("{out}/{}.dfy", r.name);
                let hdr = "include \"../lib/Pcode.dfy\"\ninclude \"../platform/Hv.dfy\"\ninclude \"Tables.dfy\"\n\n";
                std::fs::write(&file, hdr.to_string() + &text).map_err(|e| format!("{file}: {e}"))?;
                println!("{}: contract, {} parameters, {} outputs", r.name, c.params.len(), c.outs.len());
                contracts.insert(r.name.clone(), c);
                specs.insert(r.name.clone(), r);
                continue;
            }
            if let Some(cn) = r.implements.clone() {
                let c = specs.get(&cn).ok_or(format!("{}: implements {cn}: no such contract (translate it first)", r.name))?;
                implement(&mut r, c)?;
            }
            for (pc, tc) in r.table_calls.iter_mut() {
                tc.words = table_words(&image, tc.base, tc.count)?;
                tables.push((r.name.clone(), *pc, tc.contract.clone(), tc.words.clone()));
            }
            if let Some(cn) = &r.implements {
                impls.entry(cn.clone()).or_default().insert(r.entry);
            }
            let cfg = lift::lift(&prog, &r, &contracts)?;
            let frame = match &r.frame {
                Some(f) => Some(legacy::parse_num(f).ok_or(format!("{}: frame {f} is not a number", r.name))?),
                None => None,
            };
            // what a call changes, for the stack analysis: the callee's outputs but those it restores
            let outs = |c: &str| contracts.get(c).map(|k| k.outs.iter().filter(|x| !k.saves.contains(x)).cloned().collect()).unwrap_or_default();
            let (cfg, slots, r1_at) = slots::promote(&cfg, frame, lift_slots, &r.buffers, &outs);
            let mut parts: Vec<(String, String, Vec<String>)> = vec![];
            let mut head_cuts: Vec<String> = vec![];
            let (text, contract) = if segments {
                legacy::gen(&prog, &r, &cfg, &slots, &contracts, &opts)?
            } else {
                // automatic cut points (cutplace.rs; PCVR_CUT_EVERY instructions, 0: none)
                let every: usize = std::env::var("PCVR_CUT_EVERY").ok().and_then(|v| v.parse().ok()).unwrap_or(60);
                let mut r = r.clone();
                if every > 0 {
                    let fixed: std::collections::BTreeSet<u64> = r.cuts.iter().map(|&a| pcode::ea_of(a)).collect();
                    for a in cutplace::place(&cfg, &fixed, every, 2 * every) {
                        r.cuts.push(a);
                        r.loops.entry(a).or_default();
                    }
                }
                let (t, c, st) = emit::gen(&prog, &r, &cfg, &slots, &r1_at, &contracts, &opts)?;
                println!("{}: {} blocks, {} values, {} φs after opt", r.name, st.blocks, st.values, st.phis);
                for w in &st.lint {
                    println!("{}: lint: {w}", r.name);
                }
                if difftest > 0 {
                    difftest_routine(&r.name, &st, difftest)?;
                }
                parts = st.parts;
                head_cuts = st.head_cuts;
                (t, c)
            };
            let mut hdr = String::from("include \"../lib/Pcode.dfy\"\ninclude \"../platform/Hv.dfy\"\ninclude \"Tables.dfy\"\n");
            let mut incl: BTreeSet<&String> = r.calls.iter().collect();
            incl.extend(r.implements.iter());
            for c in incl {
                hdr += &format!("include \"{c}.dfy\"\n");
            }
            if !slots.is_empty() {
                hdr += "include \"../lib/Lift.dfy\"\n";
            }
            let file = format!("{out}/{}.dfy", r.name);
            if parts.is_empty() {
                std::fs::write(&file, hdr + "\n" + &text).map_err(|e| format!("{file}: {e}"))?;
            } else {
                // cut points (doc/pcvr-design.md §20): a file per method, so that Boogie's work on
                // one method's file is that method's; the shared definitions in {name}_P
                let inc = |cs: &[String]| cs.iter().map(|c| format!("include \"{c}.dfy\"\n")).collect::<String>();
                for (pn, pt, calls) in &parts {
                    let pf = format!("{out}/{pn}.dfy");
                    let ph = if pn.ends_with("_P") { hdr.clone() } else { format!("include \"{}_P.dfy\"\n{}", r.name, inc(calls)) };
                    std::fs::write(&pf, ph + "\n" + pt).map_err(|e| format!("{pf}: {e}"))?;
                    if !pn.ends_with("_P") {
                        println!("{pn}: cut of {}", r.name);
                    }
                }
                let h = format!("include \"{}_P.dfy\"\n{}", r.name, inc(&head_cuts));
                std::fs::write(&file, h + "\n" + &text).map_err(|e| format!("{file}: {e}"))?;
            }
            let cuts: Vec<String> = cfg.cuts.iter().map(|c| format!("{c:#x}")).collect();
            let sl: Vec<String> = slots.iter().map(|s| format!("{}:{}", legacy::slot_name(s.0), s.1)).collect();
            println!("{}: {} instructions, cut points {}; slots [{}]", r.name, cfg.insns.len(), cuts.join(", "), sl.join(" "));
            contracts.insert(r.name.clone(), contract);
        }
    }
    let mut t = String::from("include \"../lib/Pcode.dfy\"\ninclude \"../platform/Hv.dfy\"\n\n// Generated by pcvr -- do not edit.\n\n");
    for d in data.values() {
        t += &(emit::data_table(d).join("\n") + "\n");
    }
    let file = format!("{out}/Tables.dfy");
    std::fs::write(&file, t).map_err(|e| format!("{file}: {e}"))?;
    println!("Tables: data tables, {}", data.len());
    // the table calls are sound for targets that implement the contract: report those that do here
    for (n, pc, cn, ws) in &tables {
        let ws: BTreeSet<u64> = ws.iter().copied().collect();
        let have = impls.get(cn).cloned().unwrap_or_default();
        let (done, todo): (Vec<u64>, Vec<u64>) = ws.iter().partition(|w| have.contains(w));
        let hx = |v: &[u64]| v.iter().map(|w| format!("{w:#x}")).collect::<Vec<_>>().join(" ");
        println!("{n}: table call {pc:#x}: {} targets; implementing {cn} here: {} [{}]; assumed: {} [{}]", ws.len(), done.len(), hx(&done), todo.len(), hx(&todo));
    }
    Ok(())
}

/// a routine that implements a contract takes the contract's requires, ensures, ghost, hole,
/// modifies and saves; its own spec adds only what is local (frame, saves, calls, loops, hints)
fn implement(r: &mut spec::Routine, c: &spec::Routine) -> pcode::Res<()> {
    if !r.requires.is_empty() || !r.ensures.is_empty() || r.ghost.is_some() || !r.modifies.is_empty() || r.writes.is_some() {
        return Err(format!("{}: implements {}: requires, ensures, ghost, modifies and writes come from the contract", r.name, c.name));
    }
    if r.hole.is_some() && r.frame.is_none() {
        return Err(format!("{}: implements {}: the hole comes from the contract", r.name, c.name));
    }
    r.requires = c.requires.clone();
    r.ensures = c.ensures.clone();
    r.ghost = c.ghost.clone();
    r.hole = c.hole.clone();
    r.modifies = c.modifies.clone();
    r.saves.extend(c.saves.iter().cloned());
    Ok(())
}

/// the words of a table in hv.bin: `count` big-endian words from EA `base` (image offset: its low
/// 32 bits, as code in image page k runs at EA (2k) << 32 | offset, SPEC A1)
fn table_words(image: &[u8], base: u64, count: u64) -> pcode::Res<Vec<u64>> {
    let off = (base & 0xffff_ffff) as usize;
    if base >> 32 != 2 * (off as u64 >> 16) || off + 4 * count as usize > image.len() {
        return Err(format!("table at {base:#x}: not in the image as loaded"));
    }
    Ok((0..count as usize).map(|i| u32::from_be_bytes(image[off + 4 * i..off + 4 * i + 4].try_into().unwrap()) as u64).collect())
}

/// the differential test of SSA construction and the optimizer (doc/pcvr-design.md)
fn difftest_routine(name: &str, st: &emit::Stats, n: u64) -> pcode::Res<()> {
    use bb::V;
    let (flat, ssa, opt) = &st.stages;
    let width = |v: &V| match v {
        V::Reg(r) | V::Entry(r) => st.widths.get(r).copied().unwrap_or(u64::MAX),
        V::Own | V::OwnNext => 0xffff,
        _ => u64::MAX,
    };
    let (consts, dict) = (interp::consts(flat, false), interp::consts(flat, true));
    let regs = interp::regs(flat, &|x: &V| x);
    let cps = interp::callee_params(flat);
    let (mut cut, mut events) = (0, 0);
    let mut seen = vec![false; opt.blocks.len()];
    for seed in 0..n {
        let inp = interp::Input::new(seed, consts.clone(), dict.clone(), regs.clone(), cps.clone());
        let a = interp::run(flat, &|x: &V| x, &width, &inp);
        let b = interp::run(ssa, &|x: &ssa::SV| &x.0, &width, &inp);
        let c = interp::run(opt, &|x: &ssa::SV| &x.0, &width, &inp);
        if a.trace != b.trace {
            interp::sub(&a.trace, &b.trace).and(Err("traces differ".to_string()))
                .map_err(|e| format!("{name}: difftest seed {seed}: flat vs SSA: {e}"))?;
        }
        interp::sub(&b.trace, &c.trace).map_err(|e| format!("{name}: difftest seed {seed}: SSA vs optimized: {e}"))?;
        cut += a.cut as u64;
        seen.iter_mut().zip(&c.seen).for_each(|(s, &x)| *s |= x);
        events += a.trace.len();
    }
    if std::env::var("PCVR_FRONTIER").is_ok() {
        for (i, b) in opt.blocks.iter().enumerate() {
            if seen[i] && b.term.succs().iter().any(|&t| !seen[t]) {
                let ea = (0..=i).rev().find_map(|j| opt.ea.get(&j)).copied().unwrap_or(0);
                eprintln!("{name}: frontier b{i} (near 0x{ea:x}): {:?}", b.term);
            }
        }
    }
    let unseen: Vec<String> = (0..seen.len()).filter(|&b| !seen[b]).map(|b| format!("{b}")).collect();
    println!(
        "{name}: difftest: {n} runs agree ({events} events; {cut} runs stopped at the step bound; {}/{} optimized blocks reached{})",
        seen.len() - unseen.len(),
        seen.len(),
        if unseen.is_empty() { String::new() } else { format!(", not: {}", unseen.join(" ")) }
    );
    Ok(())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("pcvr: error: {e}");
        std::process::exit(1);
    }
}
