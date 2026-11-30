# PCV spike: hv.bin P-code -> Dafny/Boogie/Z3

*Historical record (2026-11-30), kept as written.* The spike ran in `/llm/pcv-spike`, outside this
repository. The Python translator `pcv.py` it describes was replaced by pcvr
([pcvr-design.md](pcvr-design.md)). Its generated files (`gen*/`), results and most probes stayed
there; the probes cited by the current documents are in `probe/`.

The question was whether translating raw P-code into annotated Dafny gives much faster results and
is much easier on a systems programmer's mind than the Lean project, at the price of a bigger
trusted base. Everything is in `/llm/pcv-spike`; the Lean repository was not touched.
Measurements: this machine, 4 solver processes (`CORES=4`), a per-query cap, single runs (±30%).

## Verdict

- **Speed:** much faster on the small routines, comparable on memset, worse on the handler.
  - Lock 3.6 s wall (Lean: 3.0 s + 0.9 s for its two pieces). Release 1.5 s. GetVersion 1.4 s.
  - memset: verified in 47 s wall on 4 cores (153 s summed solver time; largest query 10.9 s).
    Lean: about 1 minute per loop piece.
  - The library `platform/Hv.dfy`: 22 s, checked once.
  - Handler 0x5d (H5d): about 2.5 min wall, 2 obligations open (below).
  - No kernel-check step: an edited spec reruns in seconds to a minute, not a 5-15 minute build.
- **The speed appeared only after decomposition.** The naive encoding of the spec draft was slower
  than Lean, and one run crashed the machine (out of memory). Small queries came from translator
  design choices plus a few human hints and extra cut points per routine (log below).
- **Mental load:** lower for reading and debugging, comparable for writing.
  - Per-routine annotations are 4-17 lines, about the size of the `tools/gen_routine.py`
    descriptions.
  - Nothing else is written: no `Sym.lean`, no simprocs, no tactic debugging.
  - A failure names the instruction and the assertion. That is how the D5 store of 0x5d was found
    again, at once.
  - The new burden is solver lore: which definitions to `reveal`, where to add a cut point, and how
    to restate an invariant so that Z3 copes.
- **Trusted base:** much bigger. Dafny + Boogie + Z3, plus a 716-line Python translator, which is
  trusted (`Sym.lean` is not).
- **Recommendation:** continue, as a carefully restricted Dafny design or a direct Boogie backend
  with the decomposition rules below built in. Do not switch wholesale yet. Confidence: moderate
  (about 60%). Evidence that would decide it:
  - one long far function (the E22/E25 class) with small queries;
  - stack slots modelled by the translator instead of `carry` hints (H5d);
  - seed and Z3-version stability runs;
  - a differential test of the translator against Ghidra's emulator.

## What was built and how it maps onto the spec

| file | lines | role | trusted? |
|---|---|---|---|
| `pcv.py` | 649 | translator: `.pcvs` spec + `pcode.json` -> one Dafny file per routine | **yes** |
| `inline_ops.py` | 67 | P-code ops as inline bv64 expressions (what the translator emits) | **yes** |
| `lib/Pcode.dfy` | 84 | the same op semantics as Dafny functions (reference only, no longer emitted, E5) | doc |
| `lib/Mem.dfy` | 42 | abstract byte memory: `Rd8`/`Wr8`/`Zero` (3 axioms), big-endian `Load`/`Store` | **yes** |
| `platform/Hv.dfy` | 324 | Spec.lean definitions (realAddr, freeStore, storeT, ownership, rely, J/JR, rangeFree), the `Env` axiom, 16 lemmas | definitions yes; lemmas checked by Dafny |
| `specs/*.pcvs` | 4-17 each | the human annotations | yes (they are the spec) |
| `gen/*.dfy` | 104-850 | generated, never edited (`geniso/`: the same, one query per assertion) | through the translator |
| `run.sh`, `setup.sh` | | pinned toolchain, resource caps | |

**Toolchain**
- Dafny 4.11.0 with its bundled Z3 4.12.1. The two Z3 options changed are `smt.case_split=1` and `smt.relevancy=1` (E11).
- Python 3.14 venv with z3-solver 4.15.4, for side checks only.
- Caps on every run: 12 GB cgroup with no swap, 2.5 GB per Z3 process, a time limit per query.

**Property proven** (the Lean `ToCut` property for routines, with its `QT` and `relyT`):
- Every step is defined: supported ops, known userops, no division by 0, and a computed jump reaches
  only a cut point or the return address.
- Every store, `dcbzl` included, is allowed by `StoreT` (Spec.lean `storeT`: freeStore, own stack,
  lock words at 0x1bc/0x1e8, owned cells), and lies inside the routine's declared hole.
- After every instruction, the environment may change memory as `relyT` allows (`Env`). It keeps:
  the stable and boot ranges, this thread's stack, the owned cells (`ownNext` applied), J and JR.
- At each cut point: the user's invariant, plus the generated register frame.
- At the exit: return to LR at entry; `MemPost` (stable and boot ranges, stack outside the hole, J,
  JR); registers outside `modifies` unchanged; the ghost lock ownership as stated.
- Partial correctness only (`decreases *`), as in Lean.

**Mapping onto the spec draft, and the deviations**
- **Export:** none. The translator reads `data/pcode.json` and applies the Load.lean fixes: the extra
  op before `stwcx.`, `bl` link relocation, absolute `ba`/`bla`, and the per-page code EAs.
- **Registers:** canonical registers as in §7.1. A sub-register access is a shift and mask, and
  `modifies cr0` allows exactly the cr0 byte of `crall`.
- **Uniques:** per-instruction locals. The translator checks that each is written before it is read
  on every path.
- **Lock ownership:** a ghost field (Lean keeps it in memory above 2^63).
- **Control flow:** §7.7's structured reconstruction is not used. Instead:
  - Each cut point gets its own Dafny method, a *segment*.
  - A segment holds the instructions reachable from its cut point without passing another cut
    point, in topological order, each guarded by `if cur == PC`.
  - A segment returns as soon as it reaches a cut point or leaves the routine, and checks the
    target's assertion there, on that path.
  - A driver method composes the segments in a `while true` loop over the cut-point invariants, so
    Dafny checks the cut-point induction too.
  - The encoding is linear in code size and needs no CFG structuring. A loop without a cut point is
    rejected with its addresses.
- **Calls:** by contract (§7.8). The caller calls the callee's driver; the lemma `KeptCall` composes
  the memory frames.
- **Not implemented:** flag liveness (§7.3; not needed at this size), Ghidra symbols, orphan
  detection.

## Results per benchmark

Wall clock is the whole `dafny verify` run, including about 0.7 s of Dafny startup. "Solver-sum" is
the sum of the query times Dafny reports, a rough CPU figure. Logs are in `results/`.

| benchmark | result | wall | queries | solver-sum | largest query | annotation |
|---|---|---|---|---|---|---|
| library `platform/Hv.dfy` (16 lemmas) | verified | 22.0 s | 45 | 45.7 s | 20.1 s (RangeStore) | written once |
| Lock `0x1b0` | verified | 3.6 s | 4 | 3.3 s | 2.1 s | 10 lines |
| Release `0x1e0` | verified | 1.5 s | 3 | 0.4 s | 0.2 s | 7 lines |
| GetVersion `0x1cc8` (handler, returns data) | verified | 1.4 s | 2 | 0.2 s | 0.1 s | 4 lines |
| memset `0xad20` | verified (one query per assertion) | 47.1 s | 822 | 152.6 s | 10.9 s | 13 lines |
| H5d `0x6dd8` (HvxSetProtectedFlag; Lock and Release by contract) | **2 obligations open** | 159 s | 434 | 590 s | 30 s (timeout) | 17 lines |

Translating all five specs takes 0.9 s.

**Lean baselines** (SYM.md, git log)
- Lock pieces: 3.0 s and 0.9 s (E18).
- memset loop pieces: about 1 minute each, about 150 `bv_decide` leaves (E23).
- Refill: 58 s for the file.
- Full build: 332 s with 16 threads, about 9 minutes from scratch.
- 0x5d is not proven in Lean either; D5 is in FINDINGS.

**H5d: the two open items**
1. The store at `0x6e1c` to RA 0x102_0001_6618 fails `StoreT`. This is the genuine D5 violation the
   Lean project recorded the same day: an unlocked read-modify-write before the lock is taken. The
   tool reported it as a failed assertion at that instruction.
2. The cut-point assertion at the join `0x6e20`, on the path through that store, times out at 30 s.
   Not diagnosed.

Proven in H5d: the other path to the join, the prologue, and the whole second segment (both calls,
the protected-cell store under the lock, the restore of LR/r30/r31, the return).

**The annotations in full, Lock and memset** (H5d is in `specs/h5d.pcvs`)
```
routine Lock @ 0x1b0
  range 0x1b0 0x1dc
  modifies r4 cr0
  requires LockWord(RealAddr(r3)) && r3 & 3 == 0
  requires own & LockBit(RealAddr(r3)) == 0
  ghost    own == own_0 | LockBit(RealAddr(r3_0))
  reveal   OwnNext                                   # solver lore
hint 0x1bc LockStore(h1, 0x1bc, own, r3);            # library lemma for the stwcx.
loop 0x1b0
loop 0x1cc

routine Memset @ 0xad20
  range 0xad20 0xadbc
  modifies r0 r4 r5 r6 CTR cr0
  writes   r3, r5
loop 0xad3c
  invariant r6 + r5 == r3_0 + r5_0 && CTR == r5 + 1 && r5 <= r5_0
loop 0xad58                # remaining bytes: 16 * CTR + (r5 & 15)
  invariant 1 <= CTR && CTR <= 0x0fff_ffff && 16 * CTR + (r5 & 15) <= r5_0
  invariant r6 - r3_0 == r5_0 - (16 * CTR + (r5 & 15))
loop 0xad70                # extra cut point, only to keep the queries small
  invariant (r5 & 15) <= r5_0 && r6 - r3_0 == r5_0 - (r5 & 15)
loop 0xad9c                # extra cut point, only to keep the queries small
  invariant (r5 & 3) <= r5_0 && r6 - r3_0 == r5_0 - (r5 & 3)
```

**Against the Lean descriptions**
- **Lock:** Lean's description dict is about 12 lines. The `.pcvs` is 10, because the memory
  postcondition and the register frame are generated.
- **memset:** Lean has 2 invariants; this needs 4 plus the 2 split points.
  - The ad58 invariant had to be restated from Lean's form (`r6 = d + (n - r5) + 16·((r5&M)>>4 -
    CTR)`) to "remaining = 16·CTR + (r5&15)"; the original timed out.
  - Dafny's `>>` binds weaker than `-`, unlike Lean's `>>>`. Dafny caught the transcription as a
    shift-range error.
- **H5d** needed:
  - 1 line revealing 12 definitions;
  - 2 lemma hints (the boot fact, the protected-cell store);
  - 3 `carry` lines restating the saved LR/r30/r31 at every instruction. Without them, reading LR
    back through about 30 environment steps and 2 calls did not close.
  - 1 extra cut point with 2 lines of invariant.

## The decomposition style, and the experiment log

| # | change | effect |
|---|---|---|
| E1 | Dafny's default Z3 option `smt.case_split=3` | a 4-line StoreT goal: 26.5 s (0.6 s with `case_split=1`); a pure bit-vector lemma: >60 s vs 1.2 s. **Dafny's default is wrong for bit-vector code.** |
| E2 | one monolithic method per routine, one query per assertion | Lock: about 560 queries, 37 s on 16 cores, 3 timeouts at 30 s. A rerun ran the machine out of memory (before the caps). |
| E3 | one method per cut-point segment, plus the driver | Lock 34 s, one 30 s query |
| E4 | frame quantifiers opaque (`Kept`, `Rely`), carried by 3 library lemmas called after each step | still one timeout on the stwcx. path |
| E5 | **P-code ops inline as bv64 expressions**, not calls of `lib/Pcode.dfy` functions | Lock: every query ≤ 0.56 s. The function encoding (fuel, Lit, triggers) was the cost, not memory. |
| E6 | Lock without per-assertion splitting | 3.0-3.6 s. For memset each segment then times out at 60 s, so memset keeps splitting (a per-routine switch). |
| E7 | `writes d, n` + library lemma `RangeStore` (once: rangeFree ⇒ StoreT and inside the hole) | per store only "ea - d < n, sz ≤ n - (ea - d)" is left; memset store queries from >30 s to 3-15 s |
| E8 | opaque `StoreOK` and `RangeFree`; `hide *` in every segment with explicit reveals; exit checks only where an instruction can leave | small gains |
| E9 | memset: 2 extra cut points, invariant restated | memset verified, 47 s, largest query 10.9 s |
| E10 | H5d: `frame F` (r1-relative stores by lemma `FrameStore`), callee hole lemmas, `carry`, one join cut point | as in the table |
| E11 | far function 0x6_0003_0050 (`specs/far.pcvs`): Z3's default `smt.relevancy=2` | every save-helper store timed out. Hand probes (`probe/p1`-`p12`) narrowed it to: a goal `f(a) == f(b)` where `a == b` holds only by bit-vector reasoning (even when proven just before) took 17 s or timed out; with `smt.relevancy=1`, 0.05 s. The original store probe: 12 time-outs to 0, no source change. **Dafny's (Z3's) default relevancy is wrong for this code too.** |
| E12 | slot facts carried by generated `if Disj .. else drop` branches | path splitting: time-outs on unrelated later checks (probe/p6, method T), with either relevancy. Fix: the translator decides slot liveness statically and calls each slot lemma unconditionally; its precondition (`Disj`, `CallMiss`) is the obligation. A store that cannot be shown to miss a live slot is a proof error. |
| E13 | lemma contracts with `sz as bv64` for `sz: nat` (`KeptStore`, `SlotStoreOther`) | Boogie writes `nat_to_bv64(sz)`, Z3's `int2bv`; matching it against the caller's `8bv64` fact cost 3.2M resource units (others 0.2M) and timed out in the far entry segment. Found by splitting the call's preconditions into asserts and naming the query with `--filter-position` and the text log (`genfar4/K_*.dfy`). Fix: the lemmas take the size also as bv64, tied by literal cases; 0.5M. |
| E14 | segments emitted as a flat sequence of `if cur == X` blocks | every state is an if-then-else over which blocks ran; with data-dependent branches Z3 case-splits back through the chain. Probe `probe/chain`: 40 blocks with branches cost 4.4M guarded against 0.35M structured (12x); without branches only 2x. Fix: each segment is emitted as a tree following the control flow (tails after joins duplicated, path count capped at 64). |

**Rules that came out of it** (all now in the translator):
- no function calls for P-code ops;
- one method per cut-point segment, exits checked on their path;
- memory frames as opaque predicates, carried by lemmas called after each step;
- all definitions hidden in segments, revealed per routine;
- range facts proven once, as library lemmas with "inside [d, d+n)" preconditions;
- a cut point every 10-15 instructions;
- no generated branches on ghost bookkeeping (slot liveness is static);
- no int-bv conversions in lemma contracts;
- segment code follows the control flow (no dispatch on a pc variable).

Without these, the encoding the spec draft describes would not have been faster than Lean.

## Trusted base, compared

**Lean**
- Lean kernel; `bv_decide`'s compiled LRAT checker (accepted, SPEC A12).
- `Pcode/Semantics.lean` (170 lines), `Load.lean` (191), `Hv/Program.lean` (76).
- The definitions in `Hv/Spec.lean`.
- `Sym.lean` (1,327 lines), `Lemmas.lean` and `gen_routine.py` produce proofs and are not trusted.

**This route**
- **Z3 4.12.1:** about 500k lines of C++, with known (rare) soundness bugs; no proof object in this
  setup.
- **Boogie and Dafny:** large C# code bases. Trusted encodings: definite assignment,
  `opaque`/`hide`, `{:axiom}`, `decreases *`.
- **Translator** (`pcv.py` + `inline_ops.py`, 716 lines). It replaces Semantics.lean + Load.lean as
  the place where P-code meaning is decided. An error in any of the following is silently unsound:
  op templates, sizes, the big-endian register mapping, uniques, intra-instruction branches, the
  segment construction, where `Env` is placed, the `OwnNext` hook, the call encoding. It is
  readable, but denser than Semantics.lean, and untested.
- **Axioms:** read-over-write for `Rd8`/`Wr8`/`Zero` (`lib/Mem.dfy`), `Env`'s postcondition (the
  rely), Load/Store composition. Small and auditable. I argued by hand that each is satisfiable
  (memory as a total map); not checked mechanically.
- **Platform definitions:** transcribed from Spec.lean, not cross-checked mechanically. One
  subtlety found: Lean's `rangeFree` uses wrapping 64-bit sums and is meaningful only with
  memset's `n < 2^32`. The first `RangeStore` lemma was false without that bound (Z3 found the
  counterexample), so `writes` now adds `n < 2^32`.
- **Spec lint:** `assume`, `{:axiom}` and `expect` are rejected in `.pcvs` text, so hints can only
  add checked obligations.

**Failure modes specific to this route**
- A wrong translator rule passes silently. In Lean the trusted semantics is a small evaluator, and
  the 1,300-line driver can only fail to find a proof, never make a false one.
- Solver instability: timeouts moved by about 2x between runs. One H5d hint at 0x6dec passed in one
  run and failed in another until it was restated per slot.
- "Might not hold" can mean `unknown`, with no countermodel.
- `hide *` hides definitions transitively: a missing `InR` behind `StackR` made a true fact
  unprovable, and it looked like a real failure.

**Validation of the semantics** (deprioritised by the user, one line): compile the translator's
output with a concrete `Mem` to Python or C# and run it against Ghidra's emulator as `test/diff.py`
does; not started, estimated 2-3 days.

## What was hard, and what would not scale as it stands

- **Bit-vector arithmetic in context.** In isolation the loop arithmetic proves in under 1 s (Z3
  alone on the AddLt goal: 0.17 s). Inside a segment the same goal costs 5-25 s, because every query
  carries the whole segment prefix. The prefix grows linearly with the segment, which is what forces
  cut points every 10-15 instructions. Lean's symbolic execution simplifies as it goes and avoids
  this.
- **Memory aliasing through the rely.** Reading a stack slot back after N environment steps needs N
  quantifier hops (`StackKeepX`) per byte. It failed beyond 2-4 hops, hence `carry` in H5d. A long
  far function (Lean E22: about 800 steps) would need it everywhere.
  - Recommended fix: the translator models r1-relative slots of the thread's own frame as locals.
    This is justified because the rely keeps the stack and callees keep it outside their holes;
    each access then needs a frame lemma.
  - This is the biggest missing design piece.
- **The byte-array memory itself was not the bottleneck** once the frames were opaque. Making
  `Store` opaque changed nothing in memset.
- **Path explosion** is avoided by construction: a linear encoding, with branches merged by the
  solver. Lean's 70 paths in `0xb368` would become one segment with merges. Untested, so not
  claimed to be fast.
- **Concurrency and the interference model** were easy to express: `Env` after every step, ghost
  ownership via `OwnNext`. It reads more easily than Lean's `relyT` threading, and costs nothing
  once opaque.
- **Loops** need user cut points; the translator lists the addresses of any loop without one.
- **Solver brittleness** is the main risk to routine CI use. No seed, Z3-version (4.14.1) or
  `--resource-limit` sweeps were run; they are needed before deciding.

## Not done, or only estimated

- Not attempted: the refill handler `0x300`, 0x5b38, a far function.
- Not modelled: `QAt` (I1 at the TLB write) and `ExitOK`. GetVersion and H5d do not write SRR0/1,
  and those registers are not in their state.
- Not proven: termination (as in Lean).
- Not diagnosed: the H5d join timeout.
- Not built: a direct Boogie or SMT-LIB backend. The evidence suggests Dafny's surface was not the
  problem; its function encoding and default Z3 options were. A Boogie backend with native
  `[bv64]bv8` maps would remove the Dafny layer from the trusted base. That is a judgement, not a
  measurement.
- Timings: single runs on a shared machine.
