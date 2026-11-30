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

use std::collections::BTreeMap;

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
    let prog = pcode::load(&pcode_path)?;
    std::fs::create_dir_all(&out).map_err(|e| e.to_string())?;
    let mut contracts: BTreeMap<String, ir::Contract> = BTreeMap::new();
    for path in &args {
        for r in spec::parse(path)? {
            let cfg = lift::lift(&prog, &r, &contracts)?;
            let frame = match &r.frame {
                Some(f) => Some(legacy::parse_num(f).ok_or(format!("{}: frame {f} is not a number", r.name))?),
                None => None,
            };
            let outs = |c: &str| contracts.get(c).map(|k| k.outs.clone()).unwrap_or_default();
            let (cfg, slots) = slots::promote(&cfg, frame, lift_slots, &outs);
            let (text, contract) = if segments {
                legacy::gen(&prog, &r, &cfg, &slots, &contracts, &opts)?
            } else {
                let (t, c, st) = emit::gen(&prog, &r, &cfg, &slots, &contracts, &opts)?;
                println!("{}: {} blocks, {} values, {} φs after opt", r.name, st.blocks, st.values, st.phis);
                for w in &st.lint {
                    println!("{}: lint: {w}", r.name);
                }
                if difftest > 0 {
                    difftest_routine(&r.name, &st, difftest)?;
                }
                (t, c)
            };
            let mut hdr = String::from("include \"../lib/Pcode.dfy\"\ninclude \"../platform/Hv.dfy\"\n");
            for c in &r.calls {
                hdr += &format!("include \"{c}.dfy\"\n");
            }
            if !slots.is_empty() {
                hdr += "include \"../lib/Lift.dfy\"\n";
            }
            let file = format!("{out}/{}.dfy", r.name);
            std::fs::write(&file, hdr + "\n" + &text).map_err(|e| format!("{file}: {e}"))?;
            let cuts: Vec<String> = cfg.cuts.iter().map(|c| format!("{c:#x}")).collect();
            let sl: Vec<String> = slots.iter().map(|s| format!("{}:{}", legacy::slot_name(s.0), s.1)).collect();
            println!("{}: {} instructions, cut points {}; slots [{}]", r.name, cfg.insns.len(), cuts.join(", "), sl.join(" "));
            contracts.insert(r.name.clone(), contract);
        }
    }
    Ok(())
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
