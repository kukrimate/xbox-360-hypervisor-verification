# hv.bin verification

Goal: a machine-checked proof that untrusted inputs cannot take control of the Xbox 360 hypervisor
(`hv.bin`) and cannot read or write its protected memory.

- [doc/SPEC.md](doc/SPEC.md): what is to be proven: attacker model, goals, assumptions (the trusted
  base), invariants, obligations, and the status of each entry point. Every result is a statement
  about this spec.
- [doc/HARDWARE.md](doc/HARDWARE.md): the CPU and SoC facts the spec assumes, with their sources.
- [doc/SOFTWARE.md](doc/SOFTWARE.md): what hv.bin does: entry points, address translation, HV data
  structures.
- [doc/FINDINGS.md](doc/FINDINGS.md): defects found so far.
- [doc/pcvr-design.md](doc/pcvr-design.md): the translator from P-code to Dafny: its passes, the
  obligations it emits, why the lifting of stack slots is sound, and the tests of the translator.
- [doc/dafny-spike-report.md](doc/dafny-spike-report.md): the spike that compared this approach
  with the Lean one, and the solver settings it chose.
- [doc/pcv-proposal.md](doc/pcv-proposal.md): the original proposal for a P-code to Dafny verifier.
  It is superseded by pcvr-design.md where they differ.

The earlier Lean development is on branch `lean`. It proved more entry points than are verified
here so far (SPEC §5.4 lists them as the work to redo).

## How it works

```
hv.bin ──Ghidra──▶ data/pcode.json ──pcvr──▶ one Dafny method per routine ──Dafny/Z3──▶ verified
                                      ▲                    │
                     specs/*.pcvs ────┘                    │ includes
                     (contracts, invariants, checks)       ▼
                                          lib/*.dfy (P-code operations, memory, frame lemmas)
                                          platform/Hv.dfy (address translation, the rely and
                                          guarantee, the properties of doc/SPEC.md)
```

1. **Lifting.** `lift/lift.py` runs Ghidra on hv.bin and writes the raw P-code of every reachable
   instruction to `data/pcode.json`. Ghidra's P-code is trusted (SPEC A1). The P-code is committed,
   so verifying does not need Ghidra.
2. **Translation.** `pcvr` (Rust, `pcvr/`) reads a routine's spec (`specs/*.pcvs`: its address
   ranges, `requires`, `ensures`, loop invariants, checks at given instructions) and its P-code. It
   builds the control-flow graph, lifts the routine's own stack slots to variables, converts to SSA,
   optimizes, and emits a Dafny method with an assertion for every obligation: each store's target,
   each check, each invariant, the postcondition. The translator is trusted (SPEC A15, A16) and
   tested (below).
3. **Verification.** Dafny turns each method into verification conditions, and Z3 discharges them.
   A routine calls the routines translated before it by their contracts.

## Setup

The toolchain lives outside the repository, in `$PCV_TOOLS` (default `/llm/pcv-tools`):

```sh
PCV_TOOLS=/path/to/tools ./setup.sh                     # Dafny 4.11.0 (bundles Z3 4.12.1), hash-checked
cargo build --release --manifest-path pcvr/Cargo.toml   # the translator
```

## Verifying

```sh
pcvr/target/release/pcvr -o out specs/lock.pcvs specs/release.pcvs specs/far.pcvs   # writes out/*.dfy
./run.sh out/Far.dfy                                     # verify one routine
tests/corpus.py                                          # everything, with the translator's tests
tests/mutants.py                                         # the mutation tests (about 30 minutes)
```

`tests/corpus.py` runs the translator's unit tests and its differential test, translates every spec
in `specs/`, verifies each routine under a deterministic resource cap, and compares the failures with
`tests/expected.txt` (one expected failure: FINDINGS D5). `tests/mutants.py` applies each mutant of
`tests/mutants.txt`, a one-line change to a spec, and requires verification to fail at the intended
check. Both are described in pcvr-design.md. Two aids: `tests/smtdd.py` delta-debugs an SMT query
that exhausts Z3's resource limit (pcvr-design.md, Measuring), and `tests/census.py` lists the
stores to HV data at r2 + constant, the evidence for the protection map (SPEC.md §5.5).

## Reproducing the lifting

| input | version |
|---|---|
| Ghidra | 12.2 DEV, build 20260714 |
| pyghidra | 3.2.0 |
| Python | 3.14 |

```sh
sha256sum -c SHA256SUMS                                   # hv.bin and data/pcode.json as committed
GHIDRA_INSTALL_DIR=/path/to/ghidra python3 lift/lift.py   # re-lift into data/pcode.json (about 15 s)
sha256sum -c SHA256SUMS                                   # identical output
```

`data/pcode.json` has one metadata key per line, then one instruction per line, keyed by hex address,
in address order. `lift/lift.py --decomp` also writes Ghidra's decompilation to `out/decomp/all.c`, as
a reading aid; nothing depends on it.

## References

- IBM, *Cell Broadband Engine Programming Handbook*, v1.1, 24 April 2007.
- IBM, *Cell Broadband Engine Registers*, v1.5, 2 April 2007.
