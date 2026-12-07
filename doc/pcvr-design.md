# pcvr: the P-code to Dafny translator in Rust (design)

Status: stages 1–3 built, 2026-11-30 (`pcvr/`). The spec corpus (`tests/corpus.py`: Lock, Release,
GetVersion, Memset, Far, H5d, Refill) verifies with the structured output, without
`--isolate-assertions`, in 75–130 s (depending on the machine's load), including the differential
test. The one expected failure is H5d at 0x6e1c (FINDINGS D5).
- Far: 31 queries, at most 4.7M resource units each.
- Refill: 427 instructions, 102 queries, at most 75M. The counts vary from run to run (see
  "Measuring").

The mutation tests (`tests/mutants.py`) show that each kind of obligation is checked; see "The
mutation tests of the emitted obligations".

pcvr replaced the spike's Python translator `pcv.py` (doc/dafny-spike-report.md). Its first goals
were to verify the far function `0x6_0003_0050` end to end without slot bookkeeping, then the TLB
handler `0x300`.

## Why

In `pcv.py`'s output for the far function, about two-thirds of all queries are stack-slot bookkeeping:

- `SlotEnv`, `SlotCall`, `SlotReadAt`, `SlotStoreOther` and `SlotNew`;
- the `SavedAt` facts.

Its last 14 time-outs are all `SavedAt` conjuncts. Lifting the slots out of `mem` into local
variables removes that class of obligation (the mem2reg step of a compiler). `pcv.py` grew by
string templates and regex rewrites, so it is a poor base for an optimizer.

## Principles

- **Textbook algorithms.** Each pass is a close analogue of a well-known algorithm and cites it;
  nothing clever.
- **Plain data, pure passes.** Each pass is a function from one plain data structure to a new
  one. No `RefCell`, no `Rc` graphs, and no fields filled in later by other passes.
- **No tuning.** Routines have a few hundred instructions.
- **Untrusted choices.** The analyses only decide what to emit. Every fact the soundness argument
  needs is emitted as a Dafny assertion and checked there. The trusted part is the translation of
  each P-code operation and the lifting argument below, which is written down once.

## Pipeline

```
pcode.json, spec.pcvs
  │ load            serde → Program {insns, regs}; parse → Spec {routines}
  ▼
  │ lift            per routine: P-code ops → IR blocks (CFG); intra-instruction branches resolved;
  │                 stwcx./bl fixes (SPEC A1, A10); inlined helpers
  ▼ Cfg
  │ stack           stack-height analysis: Kildall forward dataflow, lattice per variable
  │                 ⊥ | Entry(r1)+k | ⊤ (constant propagation with one symbol)
  ▼ Cfg + StackFacts
  │ slots           choose slots, rewrite accesses (mem2reg-style promotion; see below)
  ▼ Cfg (slots as variables)
  │ ssa             whole routine: dominators (Cooper–Harvey–Kennedy), SSA (Cytron et al. 1991)
  │ opt             SCCP (Wegman–Zadeck 1991) with a peephole simplifier (folding, known-zero
  │                 bits for masks); copy propagation; dead-code elimination (mark-sweep from the
  │                 routine's outputs, Cytron §7.1)
  │ out-of-ssa      copies on the edges into each φ (Briggs et al. 1998)
  ▼ Cfg (optimized)
  │ structure       reducible CFG → loops, blocks, if, labelled break, return (Ramsey,
  │                 "Beyond Relooper", ICFP 2022). An irreducible CFG is an error.
  ▼ structured routine
  │ emit            one Dafny method per routine: while loops with invariants
  ▼ Far.dfy
```

The passes are built in this order and measured after each:

1. **Port without optimizing.** `load`, `lift`, `segments` and `emit`, with the output equal in
   meaning to `pcv.py`'s. Checked by verifying the existing routines (Lock, Release and the far
   function) against the same results.
2. **`stack` and `slots`.** Then measure the far function. This step alone may be enough for
   scaling test 1.
3. **`ssa`, `opt`, `structure`.** The optimizer removes the dead flag computation (`crall`,
   `xer`), the temporaries, and the masks that cannot change a value; constants fold across the
   whole routine. The emitted method has Dafny loops in place of segment methods and a driver.

### Verification conditions: one per basic block, not per assertion

`--isolate-assertions` gives one VC per check, and Boogie builds each split from a copy of the whole
method: cost (checks × method size). Far (109 blocks, ~1000 checks) was fine; the refill handler
(514 blocks, ~2500 checks) never reached Z3 within 60 s. Without splitting, its single VC timed out.

The translator instead emits `assert {:split_here} true;` at every basic-block leader of the
machine code: a successor of an instruction with two or more successors, or a sole successor that
is not the next instruction. Each VC then covers one basic block's checks, with every path to it as
assumptions. There are no invariants and no extra methods, so nothing of the whole-routine design
is lost. Refill: 70 markers, 72 VCs; Far: 22 markers, 24 VCs. Hand-placed markers at a few join
points were not enough (one region kept 981 checks, because paths reach code without passing a
marker).

Basic-block leaders alone left VCs that bundled expensive goals with their neighbours: Memset's
16-byte loop body (four stores, then the back edge) timed out as one VC although each check took
under a second alone (`--isolate-assertions`: 824 checks in 50 s). A marker therefore also goes:

- before every instruction that stores to memory (its store guard gets a VC of its own);
- before every `continue` (re-establishing a loop's invariants) and before every loop's entry
  (establishing them);
- before a spec cut point's facts (a `loop` line at a pc that is not a loop head of the CFG), so
  the facts are checked once at the join, not inside the VC of every path reaching it.
- before every instruction with a spec `check`;
- before every `return`, followed by the postcondition's conjuncts as `assert`s (`// postcondition`).

The returns needed both. Dafny checks the `ensures` once, in an exit block shared by every
`return`. Boogie gives the assertions of a block to the split that dominates it: for the exit block,
the nearest split dominating all returns. In Refill that is the split at 0x320, near the entry.
Found by the mutation tests (2026-11-30): a false postcondition of Refill made that store's VC run
out of resources, and no return failed. The batch log (`--log-format text`) listed the
postcondition in that VC. With the conjuncts asserted after each return's split, each exit proves
them in a VC of its own, and the exit block's check follows from them.

The same placement may explain part of the open item below: a join block's assertions belong to
the split that dominates the join, so a VC can contain more code than its split marker suggests.

A `loop` line at a pc that is not a CFG loop head (Refill's 0x11b8, Memset's 0xad70) is rendered as
`assert` facts at that pc: checked there, and assumed by the code after it. Until 2026-11-30 the
structured emitter dropped such lines silently, so Refill's first "verified" did not check its
0x11b8 facts; it does now.

Each VC still assumes every path to it, so a goal can be expensive in context though cheap alone:
Refill's store guard at 0x11a4 costs 0.1M alone and 30M in place, while 200 unrelated bit-vector
assignments added to the probe cost only 0.3M more. Which part of the context is to blame is open
(next step: cut down the SMT query itself). It is within the corpus cap of 400M.

The dispatcher (2026-12-03) showed that the context also includes code *after* the goal. Its store
guard at 0xc0c cost 3M with the method cut just after the guard's VC (`assume false;`, probe only),
and 116M–360M in place. Bisecting the cut point found two culprits, both large propositional
structure that the goal does not need:
- **A 118-way disjunction:** the table call's "the target is one of the words", as the lemma's
  postcondition and as the call's check. Now a predicate `{routine}_T{pc}In(t)`, hidden by
  `hide *` and revealed only inside the check's `by` block. Elsewhere it is one atom.
- **A transparent data predicate** (`FarTab`, 560 byte equalities) assumed after its `Kept`
  lemma. Its bytes matched the `Rd8` triggers of every `Env` step: 305M with the call, 31M
  without. Data-table predicates are now `opaque`, revealed only in their own lemmas and in the
  hints that read a word.

A third culprit came with the far function of syscall 0x60 (H60, 2026-12-03). Its epilogue VC ran
over the cap while each of its goals cost under 10M when the others were assumed, and one more
`Env` step after the call to `Release` flipped it from 5.5M to over 400M. Z3's statistics showed
113 boolean variables and 4 propagations at 30M: no search, only rewriting, and only with value
propagation on (`smt.propagate_values=false`: 0.7M). Delta-debugging the SMT query (the hypotheses
replaced by `true`, kept while the resource limit is still exhausted; `tests/smtdd.py`) left
mostly copies of one fact:
- **A disjunction per instruction:** `ret` is not one of the routine's instructions, as the
  header's `requires` and an implementer's entry `assert`, one `ret == pc` per instruction (41
  for H60). Dafny's encoding of the `||` chain adds a copy per prefix to each later VC. It is now
  one interval per run of consecutive instructions, `ret - lo < len` (4 for H60), which callers
  prove as before, since their `ret` is a constant outside the callee. H60's largest VC: 1.4M.

The same hunt moved the far stubs' hints into blocks (`{ ... reveal Load; assert Load(mem, A, 4)
== W; }`), so that the two reveals no longer reach every later VC; it was not the cause.

The dispatcher's largest VC went from 286M (and time-outs) to 64M. The same probes showed two
smaller rules for generated text:
- emit constants as plain literals, not `(c as bv64)`: each cast has a range check, and 560 of
  them nested under one `&&` chain timed out a predicate's well-formedness check;
- state a table's words as bytes, not as 4-byte loads, for the `Kept` lemma: as loads its cost
  grew quadratically with the table (32 words: 18M; 140 words: over the cap), as bytes 140 words
  cost 4.9M.

**Measuring.** The corpus runner (`tests/corpus.py`) caps each VC by Z3's resource count
(`--resource-limit`, 400M) rather than by time, because times vary with the machine's load: Far's
largest VC passed alone at 18 s and timed out at 30 s in the next run. The counts are not
reproducible either. Two runs of the same Refill file, each with a fresh Z3 per query
(`/restartProver`), differ in 92 of 96 VCs, by a median 2% and up to 4.5×; the 0x11a4 store's VC
has cost between 28M and 137M. So Boogie's SMT input or Z3's search varies between runs (not yet
found which). The cap is about 3× the worst count seen. The runner prints each routine's largest
VC, and compares the failures with `tests/expected.txt` (H5d at 0x6e1c, FINDINGS D5).

### Why structured loops, not segment proofs

Boogie already cuts each loop at its head, forgets only the variables the loop body assigns, and
checks the invariant on entry and around the back edge. The segment methods, the `St` record and
the driver's cut-point induction reimplement that by hand, which was needed only because `pcv.py`
emitted unstructured jumps. With structured output:

- Dafny keeps every local a loop does not assign: exactly the values with no φ at its head. The
  spec's invariants shrink to the φ variables (induction variables, `own`).
- The translator adds the memory invariant (`MemPost` against the entry memory) to each loop.
- The postcondition is checked once, at the return; there is no state record to rebuild.

Compiled code has reducible CFGs; the translator checks reducibility (every retreating edge
targets a dominator of its source) and rejects the routine otherwise. If one ever appears, the
textbook fallback is a dispatch variable over the irreducible region's entries (Erosa & Hendren
1994), not implemented now.

The optimizer is trusted (SPEC A15). It is validated by the differential test below.

### The differential test of SSA construction and the optimizer

`pcvr --difftest N` (run by `tests/corpus.py`) runs every routine's three stages on N random inputs:
the flat CFG (`bb::flatten`), its SSA form (`ssa::build`), and the optimized SSA (`opt::optimize`).
One interpreter (`src/interp.rs`), generic over the variable type, runs all three.

- **Semantics.** The operations are transcribed from `ops.rs`, that is, from the Dafny text
  the verifier sees, and not from `opt::eval`, the evaluator the optimizer folds constants with.
  A separate check compares `opt::eval` with them on random arguments, for every operation and
  size. `RealAddr` is as in `platform/Hv.dfy`. Memory is a byte map over a seeded base.
  `Env`, `Call` and `OwnNext` are fixed pseudo-random functions of their dynamic occurrence and
  of all their operands; memory enters them by a fingerprint of its contents. The optimizer
  does not reason about memory (a load is ⊥ to SCCP), so the test needs no aliasing model.
- **Inputs.** Each entry value is a random word, a small number, or one of the routine's constants
  plus a small number, masked to the register's width (the requires state the widths).
- **What is compared.** The trace of events, each carrying the values its obligation or effect
  depends on:
  - store, `dcbzl` and slot-store guards (pc, address, size, value, own);
  - assertions and nonzero checks (their truth);
  - hints and invariants (the values of their variables);
  - `Env` steps and calls (their operands);
  - the return (the outputs).
- **Pass rule.** The flat and SSA traces are equal. The optimized trace is the SSA trace with
  only true assertions removed: the optimizer never assumes an assertion, it only deletes those
  that fold to true, so the stages take the same path on every input, failing assertions included.
  A run stops after 2000 `Env` steps (one per instruction), at the same point in each stage.
- **Reaching the code.** Random inputs alone left loops spinning and branches untaken, so the
  inputs follow the usual fuzzing devices:
  - `Env` replaces all of memory one step in eight, so loops waiting on memory end.
  - Half the base memory's bytes are zero (a free lock word).
  - One aligned 8-byte group in four holds a value from a dictionary: the constants that
    comparisons use, and the run's entry values ("input-to-state": Far searches a table for its
    argument).
  - Half the random entry values are aligned like pointers.
  - A call returns a register it was passed unchanged half the time.

  With 1000 inputs per routine (12 s for the corpus), every block is reached in Lock, Release,
  GetVersion, Memset and H5d. Far reaches 106/109 blocks and Refill 442/514: the remaining branches
  test conditions inside individual handlers. `PCVR_FRONTIER=1` prints the branches no run took.
- **Does it catch bugs?** Five planted optimizer bugs, each also checked for whether it changes
  the generated Dafny:
  - Three change no output on the corpus (equivalent mutants): an off-by-one in the
    `(x << n) >> n` rule, a wrong reassociation of `(x + j) + k`, and an 8-bit width for `own`.
  - The two that do change the output are caught on the first input: dropping a mask whose
    excess bits lie only above bit 31, and replacing a φ by its first operand.
- **Not covered.** Out-of-SSA and structuring (the φ copies on edges, the `while`/`break`
  rendering), and the translation of P-code into the IR.

### The mutation tests of the emitted obligations

The differential test covers the stages that transform code. Whether the emitted obligations are
there and live is tested by mutating the specs. `tests/mutants.txt` lists one-line changes to a
spec, and `tests/mutants.py` requires each one to fail at the intended check, and there.

**The mutants:**
- **Store guard:** the TLB handler's save area one page off, outside S, fails `StoreOK` at its
  first save (0x308).
- **Lifted frame:**
  - a callee argument that may overlap the frame fails `N_Out`;
  - a frame not surely on the stack fails `FrameOK`;
  - a frame too small for the saves turns them into plain stores, which fail `StoreOK`.
- **Table jump:** a handler missing from the jump list fails the table assertion.
- **Spec `check`:** a false claim at the TLB write.
- **Loop invariants:** an invariant false on entry; an invariant not maintained.
- **Postconditions:**
  - a false `ensures` of a routine (Lock);
  - a false claim at the vector's exits, that every exit leaves HV mode.
- **Spec fact:** a false fact at the cut point 0x11b8, which is not a loop head.
- **Reachability:** `check PC false` at each routine's returns (all four exits of the TLB handler)
  must fail. This shows that the returns are reachable, so no contradictory `requires`, hint or
  assumption makes a result vacuous.

**Result (2026-11-30):** all 18 mutants are killed, in 435 s. One kill, the vector's postcondition,
is by "out of resource" (below).

**Out of resource.** A failing assertion needs a counterexample: a model of the whole path. In
Refill's quantified contexts, Z3 sometimes gives up at the resource cap instead. Such a result
counts as a kill when the VC Z3 gave up on contains the intended check, since `tests/corpus.py`
shows the same VC verifying without the mutation. The runner marks these kills.

**Equivalent mutants found** (no difference in what the code satisfies, so they cannot be killed):
- `r3 + 0x1000` as the VPN in `I1tlb`, which reads only the VPN's large-page bit;
- `r13 & !0xc000` in place of `!0xc040` at 0x11b8, where r13's 0x40 bit is clear.

`ExitOK(SRR0_0 + 4, …)` is not equivalent, but is a weak mutant. Every exit except 0x11f0 satisfies
ExitOK's other disjunct, SRR1[HV] = 0, so the mutant is false only on the 0x11f0 paths that return
to HV code. Before the postcondition was asserted at each return, it survived. The vector's
postcondition mutant is now the stronger claim that every exit leaves HV mode.

The earlier mutation checks, kept for the record: the toy of `probe/lift/toy/` (four mutants of
the lifting obligations), and the table-jump check of the first Refill run.

## IR

```rust
enum Var { Reg(RegId), Tmp(u32), Slot(SlotId) }      // Tmp: a P-code unique, renamed per instruction
enum Expr { Var(Var), Const(u64), Op(OpKind, Size, Vec<Expr>), Load(Size, Box<Expr>) }
enum Stmt {
    Set(Var, Expr),
    Store(Size, Expr, Expr),            // address, value
    Zero128(Expr),                      // dcbzl
    Call(CalleeId, ...), Env,           // one environment step after each instruction
    Assert(Fact),                       // obligations from the passes (see below)
}
enum Term { Goto(BlockId), If(Expr, BlockId, BlockId), Ret(Expr), Exit(Ea) }
struct Block { insn: Ea, stmts: Vec<Stmt>, term: Term }
struct Cfg { blocks: Vec<Block>, entry: BlockId }
```

SSA keeps this shape: `Var` gets a version number, and blocks get φ lists. Out-of-SSA turns the
φs back into copies before structuring.

## Stack slots

### Analysis (untrusted)

The `stack` pass computes, for each address operand of a load or store, whether its value is
`s0.r1 + k` for a known constant `k`. It is a standard monotone framework over the routine's whole
CFG, loops included, with a flat lattice per variable.

- At the entry, `r1 = Entry+0`.
- `INT_ADD` and `INT_SUB` with a constant shift `k`; `COPY` copies the value; every other
  operation gives ⊤.
- A call keeps `r1` if its contract says so: `r1` is not among the callee's outputs, or is among
  those it `saves` (`ensures r1 == r1_0`; Far, called by 0x69).

The `slots` pass groups the accesses with known `k`. A slot is an `(k, size)` pair such that:
- `[k, k + size)` lies in the frame `[−F, 0)`;
- every access that overlaps those bytes has exactly that `k` and size.

This is the promotability rule of LLVM's mem2reg, and with only exact-match slots there is no
splitting as in SROA. A slot is named by its offset, e.g. `sl_m30` for `−0x30`.

### Rewriting, and the obligations it emits (checked by Dafny)

**Slot accesses.**
- A store to a slot becomes `sl_m30 := v`. A load from a slot becomes `x := sl_m30`.
- Each one carries `assert ea == s0.r1 - 0x30;`. If the analysis were wrong, this assertion would
  fail; it could not make the proof unsound.

The obligations below are stated against the whole frame `[r1_0 − F, r1_0)` as one interval, not
per slot (2026-11-30). Per-slot forms made Z3 unfold `RealAddr` once per slot, pair and access, and
Far's entry and `ids` checks timed out at 10 s. The frame-level forms cost at most 1.5M each.

**Every other access** carries `assert N_Out(ra, n, r1_0);`, where `N_Out` is
`Apart(ra, n, RealAddr(r1_0 − F), F)`: the access misses the frame. This applies to:
- every other load and store;
- every `dcbzl` line.

**Every call** carries `assert N_Miss(lo, len, r1_0);`, where `N_Miss` is
`Clear(lo, len, RealAddr(r1_0 − F), F)`: the frame lies outside the callee's hole.

**Once, at the start of the routine's method:** `assert FrameOK(h1, r1_0, F);` (`lib/Lift.dfy`):
the frame lies on our stack. These are the same preconditions as `FrameStore`, so the frame also
lies in our hole.

**Every slot store** keeps the real store's guarantee, as
`SlotStore(h1, pc, own, r1_0, F, j, n);` with `j = F + k` the slot's constant offset from the
frame's bottom (`lib/Lift.dfy`). Its preconditions are `FrameOK(h1, r1_0, F)`, matched as asserted
at entry, and `j < F && n <= F − j` on constants; the address identity is proven once, in the
lemma. The earlier form passed the address `r1_0 − 0x30` to `FrameStore`, whose preconditions then
had to be proven by bit-vector reasoning in every routine's context: Far's prologue VC (six slot
stores) cost 79M with them and 0.1M without; with `SlotStore` Far's largest VC is 3.1M.

**Checked by the translator, on constants:** every slot lies in `[−F, 0)`, and the slots are
pairwise disjoint. A violation is a translation error.

**What the frame-level form gives up:** an access into an unpromoted part of our own frame fails
`N_Out`, and a callee whose hole overlaps our frame fails `N_Miss`, even when no slot is touched.
The stack analysis turns every frame access it understands into a slot access. So the first case
needs a frame address the analysis cannot follow, which the lint reports. The second case is the
deferred escape case below.

**Slot values.** The slot variables are locals of the routine's method. Their initial value is
`Load(mem_0, slot)`, so the relation below holds from the start, and no definite-assignment
analysis is needed.

**Specs.** Cut-point invariants name slots directly: `sl_m30 == r27_0` replaces
`SavedAt(h1, mem, r1_0 - 0x30, r27_0)`. The `slots` keyword and `lib/Slots.dfy` go away.

So no escape analysis is needed for soundness. A pointer to a slot that escapes and is later
dereferenced shows up as a failing `N_Out` assertion: a verification failure, not an unsound
proof. An escape analysis can come later to give better error messages.

**Loads through unknown pointers (`havoc PC`, 2026-12-03).** A load whose address comes from
memory the spec says nothing about (0x52 reads a length word through a pointer set at run time)
cannot be shown to miss the frame, so its `N_Out` fails. For such a load the spec may say `havoc
PC`: the loaded value is rendered as an arbitrary value (`x := *;`), with no `N_Out`. This is the
usual over-approximation: whatever the real load reads, also from the frame's slots, is one of
the abstract values, and a load changes nothing else, so the relation is kept. The cost is that
nothing is known of the value. A mutation test checks that 0x52 fails `N_Out` without it.

**Escaping frame addresses (deferred, 2026-11-30).** Promotion looks only at the routine's own
known-address accesses, so a slot whose address is passed to a callee (`addi r3, r1, -k; bl`) can
still be promoted. This stays sound: if the callee may write the slot, its hole contains it and the
call's `N_Miss` assertion fails; a callee writing past the buffer it was given fails its own proof
(`StoreOK`, `Kept` outside its hole). The cost is a false alarm. The fix, when one shows up: an `r1 + k`
value flowing into a call argument or a stored value makes the bytes it may reach unpromotable.

### Why this is sound: the lifting argument (trusted, proven on paper here)

**The relation.** Let `S` be the union of the slots' bytes (real addresses). The abstract state
(the Dafny program) relates to the real state (the P-code semantics, `mem`) by:

Let `Fr` be the frame's bytes, `[RealAddr(r1_0 − F), RealAddr(r1_0 − F) + F)`; `S ⊆ Fr` (translator check).

> registers equal; `mem_real` = `mem_abs` outside `S`; and for each slot `i`,
> `Load(mem_real, slot_i, n_i)` = `sl_i`.

Each kind of step preserves it:

| Step | Why the relation is preserved |
|---|---|
| Register operations | Identical on both sides. |
| Slot store or load | The asserted address is `slot_i`. The real side changes or reads exactly `slot_i`'s bytes, and the slots are disjoint, so the other slots are untouched. |
| Other store, load or `dcbzl` | `N_Out` holds: the bytes lie outside `Fr ⊇ S`, so both sides write or read the same bytes. |
| Environment step | `FrameOK` puts `Fr` on our stack. The real step satisfies `Rely`, which keeps every `StackR` byte (`Keep`), so `S` is unchanged. Take the abstract step to be the same memory change outside `S`, which satisfies `Env`'s ensures because `J`/`JR` read only page-table and root addresses (`Hv.dfy:108–111`), never `S`. |
| Call | The callee's contract relates `mem_real` to `mem_real'`. `N_Miss` puts `Fr ⊇ S` outside the callee's hole, so `S` is unchanged. Take `mem_abs'` = `mem_real'` outside `S`. The contract still holds for the abstract pair if it mentions memory only through `MemPost` (Kept outside the hole, `J`, `JR`). **Checked by the translator:** a callee's `ensures` and `requires` do not mention `mem`; Lock and Release satisfy this today. |
| Exit | The postcondition is `MemPost(hole) ∧ ensures`. `S ⊆ Fr` lies inside the hole (`FrameOK`), and `J`/`JR` do not read `S`, so it holds for `mem_real` iff it holds for `mem_abs`. The `ensures` may not mention `mem` (translator check). |
| Cut points | Invariants are about the abstract state, so the relation simply carries through. |

**Status of this argument:** trusted, on paper. A Dafny proof of the per-step simulation lemmas
(`probe/lift/sim.dfy`, unfinished) is deferred: covering more code comes first (2026-11-30).
The toy `probe/lift/toy/` checks that the emitted obligations are cheap (≤ 0.8M resource units each)
and that each kind of error makes them fail (four mutants, each failing at the intended line).

**SPEC A16:** the lifting argument above, and the translator's emission of the obligations it
lists. Validation:
- mutation tests (`tests/mutants.txt`, the `lifted frame` mutants): a callee argument that may
  overlap the frame fails `N_Out`; a frame not surely on the stack fails `FrameOK`; a frame too
  small for the saves turns them into plain stores, which fail `StoreOK`;
- later, differential runs against Ghidra's emulator.

## Interrupt vectors (scaling test 2: the refill handler `0x300`)

The refill handler is not a called routine: it is entered by the hardware with the interrupted
context's registers, has no stack frame (it uses r1 as a scratch register), calls nothing, and ends in
`rfid`. The statement to reproduce is Lean's `Refill.refill` (`Hv/Refill.lean`, SPEC §5.4): from a
state at the vector with HSPRG0 and HSPRG1 as boot sets them and the image on the constant ranges,
under `hv.rely`, for every run:
- every jump goes to an instruction of hv.bin; the one indirect jump (`0x358`, `bctr`) takes its
  target from the constant table at `0x8c0`;
- at the TLB write (`0x11c0`, `mtspr PPE_TLB_VPN`), I1 holds of PPE_TLB_RPN and r3 (`hv.QAt`);
- every store goes to `hv.freeStore` (G3, G4; so J, JR and the constant ranges are kept);
- at every exit (`rfid`), `hv.ExitOK srr0 srr1` (G1).

The code: 427 instructions in `0x300–0x360`, `0xb9c–0xbf4`, `0x1018–0x1548`, `0x1604–0x16b8`, four
`rfid` exits (`0x106c`, `0x11f0`, `0x16b8`, `0xbf4`), loops only in the sibling lock (`0x11b8`–`0x1244`)
and the SLB reload (`0xbc0`). Its user operations are `sync`, `eieio`, `tlbiel`, `slbia`, `slbmte`
(no-ops, as in `Hv/Program.lean`) and `rfid`.

**A `vector` routine** (new spec keyword) differs from a called routine only in these points:

| Point | Called routine | `vector` |
|---|---|---|
| Entry requires | `LR_0 == ret`, `ret` not internal | none: no `ret` parameter |
| Return | `RETURN`/`BRANCHIND` to `ret`: `assert e == ret` | `rfid` (user operation 63, then `RETURN SRR0`) is an exit: the `ensures` are checked there. No other `RETURN`. |
| Memory hole | the spec's `hole`/`frame` | none: `MemPostV(mem_0, mem)` (`KeptV`: `Kept` without the stack part, which the weaker rely does not give; `KeptVStore`, `KeptVZero`, `KeptVEnv`). Stores are checked with `StoreOK(h1, pc, own, 0, 0, …)`. With `requires own_0 == 0` this makes each store's `StoreOK` exactly `FreeStore` (`StoreT` minus the stack, locks and owned cells), Lean's guarantee. |
| Environment | `Env`: `Rely` keeps Stable, Boot, our stack, our locks | `EnvV`: keeps Stable and Boot only, Lean's `hv.rely` (new axiom in `Hv.dfy`, plus `KeptEnvV`) |
| h1 | the thread's HSPRG1 | the same, tied by `requires HSPRG1 == h1` |

**The indirect jump.** New spec keyword `jumps PC T1 T2 …`. The translator turns the `BRANCHIND`
at PC into a chain of branches `if t == T1 … else if t == T2 … else { assert t == Tn; … }`. The
final assertion is the "defined step" obligation (the jump goes to one of the targets). It follows from the table's contents: `requires Image(mem_0)`, a new
predicate in `Hv.dfy` stating the sixteen u16 entries at RA `0x100_0000_08c0` (read from hv.bin,
as Lean's `hv.imageMem`). `Kept` already carries the Stable bytes from `mem_0` to the current
memory through stores and environment steps, so a `hint` at the table load (`0x350`) calls the
lemmas `KeptImage(mem_0, mem)` (giving `Image(mem)`) and `ImageEntry(mem, r1 >> 1)` (the entry
read is one of the seven handlers). This is the same precondition Lean has
(`Agrees constRanges imageMem`), restricted to the bytes read.

**I1 at the TLB write.** New spec keyword `check PC EXPR`: an `assert EXPR` at the start of the
instruction at PC, with the spec's register names. Unlike `hint`, it is part of the statement.
`check 0x11c0 I1tlb(PPE_TLB_RPN, r3)`; `I1tlb` is ported to `Hv.dfy` from `Spec.lean`.

**Spec invariants** come from Lean's `Refill.A` at the loop heads: HSPRG0/HSPRG1 are never written,
so their shape is an entry fact SSA carries for free; the loop heads need I1 of r1/r3 and r13's lock
address. The other Lean cut points (the handlers, the tails) are not loop heads and need nothing.

**Partial reads of P-code temporaries.** `mtocrf` reads byte 7 of an 8-byte unique. A read of
`(off, size)` inside a unique written as `(off0, size0)` is the register subpiece read `RegRd`.

**Result (2026-11-30).** `specs/refill.pcvs` verifies: 72 queries, 0 errors, 37 s. It reveals J and
JR (with `Jpte`, `PteAddr`, `RootAddr`, `JRroot`), as Lean's `refill_piece` unfolds them: the
segment 8/9 and user-mode paths need the PTE and root shapes. Mutation check: dropping the target
`0x1124` from `jumps` fails at the table assertion, and only there.

**Out of scope here, as in Lean:** I3 (the sibling lock), G2, `0x400` (the same handlers; a second
spec once `0x300` verifies).

## Syscalls: the dispatcher and the handler contract (implemented 2026-12-03)

### Goal
Reproduce Lean's `Syscall.syscall` (branch `lean`, `Hv/Syscall.lean`; SPEC §5.4) in two independent
parts:
- **The dispatcher.** For thread `h1`, from a state at `0xc00` (SRR0/SRR1 as the `sc` set them,
  HSPRG0/HSPRG1 as boot sets them, the image on the constant ranges, no lock held), under the
  thread's rely:
  - every store passes `StoreOK`;
  - every jump goes to an instruction of hv.bin;
  - every `rfid` satisfies `ExitOK`.

  This holds provided every handler the table names meets one contract, `Handler`.
- **Each handler**, verified against `Handler`.

Lean expressed the dispatcher's reliance on the handlers as the hypothesis `hrest`. Here it becomes
a list: the table's 118 distinct targets, each either verified against `Handler` or still assumed.
SPEC §5.4 and `tests/corpus.py` report that list.

### The code (hv.bin; SOFTWARE.md §6)
- `0xc00`–`0xc30`: saves r1 and r4 to the save page S, at HSPRG0 + 0x38 and + 0x48. Then it
  branches:
  - to the panic `0x218` if SRR1 < 0;
  - to `0xa5c` on cr4 (from SRR1);
  - to the fast return `0x998` if the kernel's r1 is 0;
  - otherwise to `0xb04`.
- `0xb04`: panics if r0 ≥ 0x78 (`0xa10`).
- `0xb1c`–`0xb38`: loads the word at EA 0x2_0001_5fd0 + 4·r0 (RA 0x102_0001_5fd0, already in
  `Stable`), and panics if it is above 0xffff.
- `0xb3c`–`0xb58`: sets LR to that word, sets r1 = HSPRG1 + 0x1f00, pushes r2 (`stdu`, so
  r1 = h1 + 0x1ef8), sets r2 = 0x2_0000_0000, and calls `blrl`.
- `0xb5c`–`0xb98`: clears r0 and r4–r12, restores r2 from the stack, and restores LR, r1 and r13
  from S. Then `rfid`.
- The SLB-reload loops `0x9cc`, `0xac8` and `0xbc0` belong to the fast return, the context switch
  and the fault return. The other exits are `0xa0c`, `0xa58`, `0xb00` and `0xbf4`.

The table holds 120 words: 118 distinct handler addresses, from `0xc34` to `0xb368`, with `0x2bb8`
three times. Every handler returns to `0xb5c` through `blr`, or panics. The only `rfid`s are the
dispatcher's (Lean's `exits`), so a single call contract covers every handler.

### 1. The handler contract
A new spec block declares a contract without code:

```
contract Handler
  reads    r0 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 ... SRR0 SRR1 HSPRG0 HSPRG1   # grows as handlers need
  modifies r0 r3 r4 ... SRR0 SRR1 ...                                       # grows as handlers need
  saves    r1 r13
  requires r1 == h1 + 0x1ef8 && r2 == 0x2_0000_0000 && LR == 0xb5c && own == 0
  requires r13 == HSPRG0 && HSPRG1 == h1 && HSPRG0 & 0xffff_ffff_ffff_8fff == 0x62_001b_0000
  requires BootFacts(mem)
  hole     RealAddr(h1 + 0x200), 0x1cf8          # this thread's stack below the pushed r2
  ensures  own == 0 && ExitOK(SRR0_0, SRR1_0, SRR0, SRR1)
```

- **Origin.** These are Lean's `A` at a handler entry and at `0xb5c`, together with its `Base`.
  Memory is covered by `MemPost` with the hole:
  - the stable and boot ranges are kept;
  - J and JR hold;
  - the stack at and above r1 is kept, so the pushed r2 survives.

  Stores anywhere else are covered step by step by `StoreOK`, as everywhere.
- **In Dafny.** pcvr writes `Handler.dfy`: a method with this header and no body, marked
  `{:axiom}`. The dispatcher calls it.
- **Implementing it.** A handler spec says `implements Handler`. pcvr then builds that method's
  parameters, `requires`, `ensures`, hole and frame from the same contract text, so the handler is
  verified against exactly the header the dispatcher assumes. The handler spec adds only what is
  local to it: `frame` (lifted slots), `calls`, loops, hints, `reveal`.
- **Translator checks:**
  - a handler that implements a contract reads only the contract's `reads` and writes only its
    `modifies`;
  - its frame lies inside the contract's hole (`FrameOK` already places it on the stack).
- **Already-verified handlers.** The specs of GetVersion (0x00) and 0x5d are restated as
  `implements Handler`. Their current `requires` are the contract's first line.

### 2. The table call
A spec line names the call site, the contract and the table (base EA, number of words):

```
calls table 0xb58 Handler 0x2_0001_5fd0 0x78
```

- **The words.** pcvr reads them from hv.bin at each translation (`--image`, default `hv.bin`; image
  offset = the EA's low 32 bits, SPEC A1). They go into the routine's own file, which avoids a
  committed copy that could drift from hv.bin:
  - the opaque predicate `Syscall_Tb58(m)`: the 120 words as loads from m. The dispatcher
    requires it of its entry memory (obligation 7: the table is in `Stable`);
  - the predicate `Syscall_Tb58In(t)`: t is one of the 118 distinct words;
  - the lemma `Syscall_Tb58At(h1, lo, len, m0, m, ea)`: if `m` kept `m0` (`Kept`, so `Stable` is
    unchanged) and `ea` is a word of the table, then the word loaded at `ea` satisfies
    `Syscall_Tb58In`. Its proof is an `if` chain over the 120 addresses. The spec calls it as a
    hint at the load `0xb30`.
- **At the call** (`blrl`, a `CALLIND` that links): pcvr asserts `Syscall_Tb58In(target)`
  (`// the call goes to a table target`), revealing the predicate only for that check (see
  Measuring). Then it calls by the contract, as for a direct call.
- **Coverage.** The call is sound for targets that implement the contract. pcvr prints, for each
  table call, the targets with an `implements` spec in the run and the targets still assumed;
  `tests/corpus.py` prints that line. The dispatcher is VERIFIED for any table whose targets meet
  `Handler`. The full syscall result also needs every target verified.

### 3. A vector with the thread's rely
Refill runs under `EnvV`: others keep only the stable and boot ranges, and its stores may not reach
the stack (`StoreOK` with hole 0, 0). The dispatcher writes its stack and relies on the pushed r2
surviving the call. So a vector spec may say `rely thread`. pcvr then treats its memory as a
routine's:
- the environment step is `Env(h1, own, mem)`, whose `Rely` keeps this thread's stack;
- the spec's `hole` is the store guard's hole and the postcondition's (`MemPost`). The dispatcher's
  hole is the whole stack, `RealAddr(h1 + 0x200)`, 0x1d00, which makes `MemPost` the same as
  `MemPostV`;
- calls are allowed, with `KeptCall` as in routines.

No `KeptV` lemmas were needed, unlike the design's first draft.

### 4. The dispatcher's spec
`specs/syscall.pcvs`:
- `routine Syscall @ 0xc00`, with `vector` and `rely thread`;
- ranges `0x998`–`0xbf4` and `0xc00`–`0xc30`;
- `stops 0x218`: a branch to the panic ends the path with no obligation (`while true`, out of
  scope, SPEC §1);
- `calls table 0xb58 Handler …`;
- `requires`:
  - HSPRG0 and HSPRG1 as boot sets them;
  - `BootFacts(mem)`, for the handlers;
  - the table predicate, added by pcvr;
  - `own == 0`, as for every vector;
- `ensures ExitOK(SRR0_0, SRR1_0, SRR0, SRR1)`;
- `modifies` every register the handlers may change (G2 is open);
- two hints: the table lemma at `0xb30`, and `BootKept` before the call.

The three SLB loops need no invariants: the facts used after them (r13, SRR0, SRR1) are not written
in the loops, and the structurer carries such values across loops.

### 5. Decisions taken (each follows Lean, or is the only sound choice)
- **r14–r31 are not preserved by the contract.** G1 and G3 do not need them. What the kernel gets
  back in registers is a G2 question, which is open.
- **Each handler `ensures own == 0`:** it releases every lock it takes (Lean's lock-ownership
  result).
- **SRR0 and SRR1 may change, under `ExitOK`,** as Lean's `Base` allows at every cut point.
- **`reads` and `modifies` are explicit lists, grown as handlers are ported.** "Every register"
  would put several hundred registers into each method header. Growing a list changes the
  dispatcher's call, which is then re-verified (seconds).
- **An implementer may prove more than the contract** (more `saves`, lifted slots in its own
  frame). The call is sound because the implementer's ensures imply the contract's. pcvr builds
  both from the same text, so they coincide except for the extra `saves`.

### 6. Translator checks
- An implementer reads only the contract's parameters and writes only its outputs (an error
  otherwise: add the register to the contract's `reads` or `modifies`). Its `requires`, `ensures`,
  `ghost`, `modifies` and hole come from the contract, and pcvr refuses them in the implementer's
  spec.
- The contract's header cannot name the implementer's instructions, so pcvr asserts at the
  implementer's entry that `ret` is not one of them.
- An implementer's lifted frame lies in the contract's hole (`FrameIn`, `lib/Lift.dfy`).
- A table call must link (`blrl`, `bctrl`).

### 7. Mutants (tests/mutants.txt)
Each of these fails where intended:
- without the table lemma, the target of `0xb58` is unknown;
- a table one word short: the lemma's precondition fails at `0xb30`;
- a dispatcher hole without the push: `StoreOK` fails at `0xb4c`;
- a contract that keeps r3: GetVersion fails its postcondition;
- a contract without `ExitOK`: the dispatcher fails G1 at `0xb98`;
- a contract that may change LR: the dispatcher fails "the call returns after the bl";
- vacuity: each of the five `rfid` exits is reachable.

`tests/mutants.py` has an `upto:` key for these: a mutant of `handler.pcvs` verifies the implementer
or the caller named by `upto`. It verifies every routine of the target spec file. Until 2026-12-03 it
verified only the last one translated, which was the right one only because each spec file held one
routine. With `handlers.pcvs`, a vacuity mutant of H09 seemed to survive because H0c was verified.

### 8. Data tables and the far-call stubs
63 of the table's targets (`0xb170`–`0xb368`) are stubs `li r11,K; b 0x77c`. `0x77c` loads the far
table's address from EA 0x80, then word K of the far table (EA 0xae80), and jumps (`bctr`) to the
far EA `w << 17 | w`: image page k runs at EA 2k << 32 (SPEC A1). LR is still 0xb5c, so the far
function returns to the dispatcher.

- **`table NAME BASE COUNT`** (in any spec block) defines the opaque predicate NAME(m), the words
  of hv.bin as byte equalities, and the lemma NAMEKept: memory that kept m0 (`Kept`) keeps them.
  The lemma is proven only if the words are `Stable`. Since §12 each table is defined once, in the
  generated `Tables.dfy` that every file includes; the same name in several specs is the same
  table. The contract `Handler` defines `FarPtr`
  (EA 0x80, one word) and `FarTab` (EA 0xae80, 0x8c words) and requires both. The dispatcher
  requires them too, and keeps them to the call by a hint.
- **A stub's spec** (`specs/farstubs.pcvs`, written by a script from the stub and the far
  function's reachable code) is one routine: the stub, `0x77c`–`0x784`, `0x7c8`–`0x7d4`, and the
  far function's ranges. `jumps 0x7d4 FAR` names the `bctr`'s one target, so pcvr checks the
  computed EA. Two hints, one at each load, keep a table from entry and, in a block, reveal it and
  `Load` to state the one word loaded (from hv.bin; the table predicate checks it). Far functions
  that take a lock are in `specs/farlocks.pcvs`.
- **Calls to the panic** (`bl 0x218`) end the path, as branches to it do (`stops`).
- A routine may now call a contract whose entry is shared with another routine's (H06 and `Ret0`
  at `0x2bb8`): the lifter picks the one the routine `calls`.
- **Assumed routines** (SPEC A11): `contract NAME @ ENTRY` is a contract without a body that a
  routine calls at ENTRY (`specs/assumed.pcvs`, Memcpy at `0xa880`). Its statement is the
  assumption; the generated file says ASSUMED. `Kept` constrains only this thread's stack, so the
  hole must cover the stack bytes the code writes (memcpy's save of d at r1 - 8), and the stores
  elsewhere must be on free memory (`RangeFree` of the destination, below real address 2^40).
- **A range given to a callee** (`writes D, N`, memset): its precondition is `RangeOK(h1, own, D,
  N)`, free memory or an interval of cells of a lock the caller holds (`OwnedRange`, SPEC §5.5);
  `RangeStore` proves each store of the callee from either case. `RangeOK` is revealed in every
  routine (its two disjuncts stay hidden), so a caller proves whichever it has.
- **Registers a callee restores** (`saves`, `ensures x == x_0`) keep their value in the stack
  analysis across the call, so a caller of `Far` (0x69) still knows r1 after it.
- **Callees with their own frames, inlined** (0x0f): a callee that writes its result into the
  caller's frame (0x29838 through r4 = r1 + 0x50) is inlined at its one call site (`inline LO HI
  RET` on the callee, its save helper and its shared epilogue), and `frame` covers the callees'
  frames too (0x70 + 0x80 + 0x60). Two rules of the stack analysis make the inlined saves and
  restores slots: `or rD,rS,rS` (`x | x`, `x & x`) is a copy, and an 8-byte store of a known value
  to entry r1 + k is remembered (`Var::Slot(k)` in the state) until a store may overlap it, so the
  reload of a saved r31 or LR keeps its value. A store to an unknown address forgets all cells;
  calls keep them (each call asserts that the frame is outside its callee's hole). The analysis
  stays untrusted: every address it decides is asserted.

### 9. Callees that write a buffer in the caller's frame (2026-12-03)
Some callees write into the caller's frame: SHA writes its digest to 0x3a's frame (r1 + 0x50),
0x5348 a key to 0x3c-0x3f's (r1 + 0x60). The frame-level checks forbid it: a callee's hole that
overlaps any of `[r1_0 - F, r1_0)` fails `N_Miss`, although it writes no slot. This is the escaped
alloca of mem2reg, and its remedy is the textbook one: memory whose address escapes is not
promoted. The spec names it, as the translator cannot know the extent a callee writes:
- `buffer K N`: the frame bytes [entry r1 + K, + N) are never lifted;
- with a buffer, a slot is lifted only if it is loaded somewhere, so what is only stored (the
  back chain `stdu` writes at the frame's bottom, arguments passed in the frame) stays an ordinary
  frame store (`FrameStore`, widened to the routine's hole by `StoreOKWiden`, `lib/Lift.dfy`);
- with a buffer, `N_Out` and `N_Miss` are stated against the span of the lifted slots,
  `[r1_0 - S, r1_0)` with S the deepest one, instead of the whole frame. The lifting argument
  needs only the slots untouched, and they lie in the span. `FrameOK` stays on the whole frame.
The saves sit at the frame's top, so a buffer below them is ordinary stack memory, which a callee
may write if its hole says so. Routines without a buffer translate as before. A wrong `buffer`
makes the proof fail, never unsound: a buffer access the analysis would have lifted becomes a
memory access, and the span check covers the slots that remain.

A callee that writes its stack below r1 and a buffer above it (SHA: `[r1 - 0x400, r1)` and
`[out, out + lout)`) states one hole covering both and the bytes between (a weaker statement than
the two ranges, so sound to assume); the caller's slots lie above the buffer, outside it. A
contract with two separate holes (a havoc of the second range before the call) is not needed so
far.

**Where it stops: 0x3c-0x3f (tried 2026-12-03, not adopted).** With 0x5348 inlined into 0x3c, two
callees break the one-hole rule. AesBlock (in 0x5348) encrypts the key in place in 0x3c's frame, so
its one hole runs from its own stack up past 0x5348's saved r31/LR, lifted slots between the two
ranges; and HmacSha (0xb458 -> 0x23060, read: stack 0x4c0, and min(len, 0x14) bytes to an `out`
passed on the stack at r1 + 0x50/0x5c) has a stack hole that covers those slots after 0x5348 has
returned, when they are dead. Both are sound to reject. The remedies, each a design change to agree
first: a contract with two holes (the havoc above), and `N_Miss` over the live slots only. A
contract that reads its stack arguments also needs `stackargs K N` (its `requires` may read [r1 +
K, + N) by `Load(mem, ...)`; each call asserts those bytes miss each lifted slot); a patch with it,
untested by a verified handler, is kept outside the repo. 0x41 and 0x42 call HmacSha too, but
need RC4 (0xb4b0/0xb4b8) and RSA (0xb3d8) contracts besides.

### 10. PTE, root and SLB stores: J, JR, JS checked at the store (agreed and implemented 2026-12-03)
Blocks 0x13, 0x1c, 0x4b (PTE stores) and 0x20 (JR's roots). Today no verified store may touch a
PTE or root cell (neither free nor owned), and that alone keeps J and JR: the generated code never
checks them, since every `Env` step ensures `J` and `JR` of the memory it returns (`platform/Hv.dfy`).
Allowing such stores without a check would let `Env` hide a broken J, so the check must be at the
store. Following the Lean plan (branch `lean`, PLAN.md Phase 4, item 2):
- **`ValOK(a, n, v)`**, a new conjunct of the guarantee asserted at every store next to `StoreOK`:
  a store that overlaps a PTE word is an aligned 4-byte store with `Jpte(v)`; one that overlaps a
  root cell is an aligned 8-byte store with `JRroot(v)`; any other store, true. Since J is "per
  cell, at every store" (SPEC §4.2: the refill handlers read PTEs without the lock), this is the
  whole obligation for J and JR; no monitor reasoning is needed for them.
- **The cells:** PTE (and NIB) cells become owned cells of the paging lock 0x6920, roots of
  0x62c0, each only after a writer census shows every writer holds that lock (SPEC §5.5 rule).
- **Callees:** `OwnedRange` and `RangeFree` stay disjoint from PTE and root cells, so memset or
  memcpy can never write them; a callee that must (none known) would need its own value check.
- **Cost:** one more assert per store; for stores into the frame or free memory it is discharged
  by the address alone (not a PTE or root address). To measure on the corpus before adopting.
- **Scope:** J and JR give I1 (G2's translation part) for these handlers. The paging lock's
  monitor invariants (the chain invariants JZ', JH, JW; JP, JD, JA) are a second step, with the
  SP / create / free obligations and lemmas C1, C2 of the Lean PROOF.md; until then the handlers
  are verified for G1, G3, G4, J and JR, and SPEC says so.

**As built.** `platform/Hv.dfy`: `JS` (SPEC §4.6) joins J and JR; `Env`/`EnvV` now *require*
J ∧ JR ∧ JS of the memory they are given and ensure it of the result (the others keep them as this
thread does); every routine requires them at entry, `MemPost` ensures them. `StoreTNotV` proves
once that no cell of the plain guarantee (`StoreT`) is a PTE, root or SLB byte, so `KeptStore`,
`KeptZero` and their vector forms also ensure J ∧ JR ∧ JS with no per-store work. A store to one of
those cells is marked `vstore PC` in the spec and emitted as `assert StoreV(own, ra, n, v)`:
an aligned PTE word under 0x6920 with `Jpte(v)`, or a root or SLB doubleword under 0x62c0 with
`JRroot(v)` or `JSent(a, v)`; `KeptStoreV` keeps `Kept` (those cells are no stable, boot or stack
cell), the invariants, and the whole stack (`StackKeepX`). The marker only selects the proof; an
unmarked store to such a cell fails `StoreOK`. First users: 0x20 and 0x1f (roots, SLB tables).
- **The three conjuncts are written out, not wrapped.** A predicate `Inv(m) = J ∧ JR ∧ JS` made
  the refill handler (which reveals J and JR) fail at four places: its facts arrived one unfolding
  further away. With the conjunction written out it verifies as before.
- **Contracts that read memory only through `table` predicates are allowed with lifted slots**
  (the A13 check): a table predicate reads only stable cells (its `Kept` lemma needs that), which
  are never stack, so it means the same with or without lifted slots. Used by `Priv`, the far
  function 0xb100 behind its stub, which needs the far-call table.
  `BootFacts(mem)` is exempt for the same reason (it reads only `Boot` cells, which `Kept` keeps
  and which are never stack; 2026-12-03): `Mirror` and `DvdVer` need P's and S's pointers.
- **A buffer followed across stores:** `StoreFacts` (read over write) for hints at the stores.
  0x1f builds its SLB entries in a frame buffer and copies them; its loops carry the fact about
  byte 6 of each entry (bits 15:12 of the doubleword), not the 8-byte load, and the hints state
  the fact at each step (without them the build loop's invariant is not proved).

### 11. Two holes, and lifted slots that are dead (agreed and implemented 2026-12-03)
Blocks 0x3c-0x3f (§9, "Where it stops"). Two textbook pieces:
- **A second hole** (`hole2 LO LEN`): a contract may write its own stack and one more range, e.g.
  AesBlock's output in the caller's frame. The call keeps memory outside both (`KeptCall` per
  hole), and the caller checks `N_Miss` for each. Sound as the union is what the callee may write.
- **Live slots only** in `N_Miss`: a backward liveness analysis over the lifted slots (Kildall, as
  the stack analysis), and at each call `N_Miss` against the slots live after it, as a
  conjunction of per-slot `Clear`s; every dead slot the hole may cover is havocked after the call
  (a fresh value), so the model stays a refinement whatever the callee wrote there. 0x5348's saved
  r31/LR are dead once it returns, so HmacSha may cover them.
With both, 0x3c inlines 0x5348 unchanged; `stackargs` (§9) carries HmacSha's stack arguments.

**As built.** First user: 0x3c (`H3c`), which verifies with 0x5348 inlined unchanged.
- **Two holes:** `hole2 LO, LEN` is allowed on assumed contracts only (an implementer would need a
  two-hole `Kept` step by step). Its postcondition is `MemPost2`: `Kept2` keeps stable and boot cells
  and the stack outside both holes. At the call `KeptCall2` folds it into the caller's `Kept` (each
  hole's stack bytes inside the caller's hole) and `KeptStackX2` keeps the stack outside both.
  AesBlock now says hole = its stack, hole2 = its output when that is in the caller's frame. The
  one interval of before also covered the bytes between the two, and so 0x3c's key slots.
- **Liveness:** `bb::slot_liveness` is the textbook backward analysis over the flattened blocks,
  iterated to a fixpoint. A statement uses a slot if it reads it, including the slots named by
  hints and invariants and returned values. Each `Call` records the slots live after it. At the
  call, the emitter asserts `Clear(hole, slot)` for each live slot and each hole; it no longer
  asserts the old whole-span `N_Miss`. **No havoc is emitted:** a dead slot is not read on any path
  before it is written again, so a fresh value would change no obligation. The variable's stale
  value is never observed, and the next write to the slot stores to memory as well.
- **`stackargs`** (§9) is ported: a contract that reads its stack arguments states `stackargs K N`,
  its `requires` may read only `Load(mem, RealAddr(r1 + C), W)` inside [K, K + N) (a syntactic
  check), and the caller asserts the region misses every lifted slot (`N_Args`), before the call
  with the hole's facts: after it, with the callee's memory effect in context, the goal was
  heavy-tailed (FMake's call at 0x26774: 6.7-159M by seed, 10M at most before it; 2026-12-06).
  First user: HmacSha (its MAC pointer and length at r1 + 0x50, 0x5c).
- **Reading the stack arguments back:** in a routine calling a `stackargs` contract, each 4- or
  8-byte frame store also states `StoreLoad` (the value reads back) and `StoreLoadFrame` (a load
  apart from the store is unchanged, at the `Load` level, triggered on `Load(Store(..))`). Hints
  carry the facts across each environment step with `StackLoadKept(h1, mem_pre, mem, a, n)`.
  `mem_pre` is a new hint name, the memory before the last `Env`: it is only a name, so any
  misuse fails to verify. Byte-level facts (`StoreFacts`, `StackKeepX`) were not enough inside
  the handler's large VCs, though each step proves alone: the solver does not chain the byte
  quantifiers through `Load` there. The same lesson as §10's byte-6 invariants.
- **Boot facts:** 0x3c's key fetch reads through the key-area pointers r2 + 0x1_63c0 (B) and
  0x1_6630 (B + 0xfd80). They are now `Boot` cells with `BootFacts` values (SPEC §4.8), so the
  stored-key copy loop's source is shown to lie in the key area or the r2 globals, apart from the
  stack.

### 12. 0x3d: PTE reads under the lock, and tables defined once (as built 2026-12-03)
- **`loadfacts`** (a routine directive): emit `StoreLoad`/`StoreLoadFrame` at its frame stores as
  for a caller of a `stackargs` contract (§11), for a routine that reads back its own stores
  through memory (`0x2a18`, `XBuf`).
- **`mem_pre` is structural:** it names the input memory of the `Env` step whose output is the
  hint's `mem` (a map from each `Env` output to its input), not the last `Env` emitted, which
  could lie on another branch. A hint at a join whose `mem` is a φ is stated on each incoming
  edge, with that edge's operand, so `mem_pre` is again the step before it on that path. A hint
  whose `mem` is no `Env` output gets an unresolvable name and fails to verify.
- **The PTE rely:** `OwnedR` holds the PTE table for the paging lock (SPEC §5.5), and the lemma
  `PteKept` carries one PTE's value across an `Env` step while the lock is held. `0x29838`
  (inlined into `XBuf`) reads a PTE twice; a chain of `PteKept` hints, one per step between the
  reads, shows the reads equal. `VOK`, `PteKFree` and `KBufKFree` state `XBuf`'s result.
- **Tables defined once:** pcvr writes every `table` into `Tables.dfy` (the same name must have
  the same extent, else an error). Before, each routine needing the far table defined its own copy
  (`FarTab`, `FarTabP`, `FarTabX`) and each caller converted one into the other by revealing both:
  560 byte equalities inside a large VC, which timed it out (a probe: the H3d batch verifies at
  once without them). The class of obligations is gone.
- **`KeptSB`:** a table's Kept lemma goes through `KeptSB`, Kept's first half (Stable and Boot
  cells). Through `Kept`, each table byte also instantiated the stack half with a symbolic h1:
  0x230 bytes took 52 s, now 10 s (a probe, growing the table: 16, 64, 560 bytes).
- **Lessons (the timeout procedure, on XBuf and H3d):** a lemma precondition that cannot be proven
  because `hide *` hides a predicate (`OwnedR`, `VOK`, `KFree`) shows up as a time-out of later
  batches, not as a fast failure; a routine whose spec omits `saves` for registers its code
  restores (XBuf: r1, r28-r31, LR) makes the caller lose r1, so its stack slots are no longer
  lifted and a frame load asserts a false `_Out`, which also times out.

### 13. The kernel-buffer views and the blobs (as built 2026-12-03)
- **Tail calls:** a `b` (no link) to the entry of a contract the routine `calls`, outside its own
  ranges, is a call with ret = LR followed by the routine's computed return through LR (`0x3358`
  ends in `b 0xe14`). The callee returns through LR, which is this routine's return address, so
  the two are the same; the caller's checks (Kept, the call's preconditions) are a normal call's.
- **`isolate`** (a routine directive): `{:isolate_assertions}` on the routine's method, one VC per
  check. For routines whose batches hold many cheap goals that time out together, while each
  verifies alone in the same context (`Seal`: all 966 checks pass isolated, in 54 s on 8 cores;
  batched, four time-outs that moved with every cut). Used by `KPage`, the four blob routines and
  0x55. The cost the markers of "Verification conditions" avoid (checks × method size) stays
  small for these routines (under 70 instructions).
- **Narrow stores keep load facts:** with `loadfacts` (or a `stackargs` callee), a 1- or 2-byte
  frame store now gets `StoreLoadFrame` too (generalized to every size): a halfword stored between
  a stack argument's store and the call (`0x3760`'s `sth` at `0x37b0`) otherwise cut the chain of
  load facts, a genuine failure of the next hint.
- **Spelling of lemma arguments:** Dafny passes a literal argument as `Lit(K)`, so a lemma's
  conclusion about `RealAddr(r1 + k)` with k = 0x50 is not the term `RealAddr(r1 + 0x50)` of the
  generated code; joining them takes a quantifier round, which instantiates every `StackKeepX`
  (one per `Env`) on the `Rd8` terms of `Load` and timed out each step of a stack argument's chain
  (10-30 s; read in the `.bpl`). The frame lemmas (`FrameLoadEnv`, `FrameLoadEnv4`,
  `CallEnvLoadKept`, `HoleClear`) therefore take the address as an expression argument
  (`r1 + 0x50`, not Lit-wrapped) and state their conclusions about it. A hint that carries a
  stack argument restates its value at every step (as H3c's), so no step needs transitivity.

### 14. Parameter homes above a handler's entry r1 (design, 2026-12-03)
**Problem.** A routine may store an argument into its home in the caller's frame, r1_0 + 0x10 +
8i for r(3+i) (the low word at + 4: the image's ABI). A handler's r1_0 is h1 + 0x1ef8, so its homes
lie in [h1 + 0x1f08, h1 + 0x1f48), above the modelled stack [h1 + 0x200, h1 + 0x1f00): 0x36
(`0x4304`, r6) and 0x22 (`0x937c`, r3) store there and would fail `StoreOK`.
**Facts (census 2026-12-03, every load and store of the image):** no instruction has a
displacement in [0x1f00, 0x2000); the only stores above a handler's r1_0 are those two homes. So
[h1 + 0x1f00, h1 + 0x2000), the top of the thread's 8 KB block, is used by nothing but these homes:
thread-private, as the stack is.
**Design.** `InStack` (`platform/Hv.dfy`), where a thread may store of its own memory
(`FreeStoreT`), covers [h1 + 0x200, h1 + 0x2000); `StackR`, the stack the Rely and `Kept` keep,
stays [h1 + 0x200, h1 + 0x1f00). The top of the block is then writable by its thread and kept by
nobody: no hole needs to cover it (`InHole` constrains only `StackR`), the Env may change it, and a
value stored there is not known after the next Env step. Sound because nobody needs it: the census
shows no reads there but the two handlers' own homes. Other threads are unaffected: their `StackR`
lies in their own blocks (h1 = 0x6a_01f6_0000 + 0x2000 t, SOFTWARE.md). No pcvr change; the handler
contract and the dispatcher's hole stay.

### 15. `keep`: a frame cell in memory whose value a routine reads again much later
**Problem.** 0x36 copies the kernel's 0x80-byte header into its frame (memcpy, so the cells are a
`buffer`, not lifted), reads its size at `0x4348` and reads it again at `0x4f1c`/`0x4f28`, about
200 steps and 60 calls later, for the memset and the copy back. Carrying the value by hints needs a
lemma at every step (as Seal's stack arguments do over ten): hundreds of lines.
**Design.** A routine directive `keep K SZ AT`: the cell [r1_0 - K, + SZ) (SZ 4 or 8) keeps, on
every path from AT, the value it has after AT's step. pcvr emits:
1. at AT, `kp := mem` (a ghost `Mem` declared at the method's top, assigned there);
2. after every memory step dominated by AT, a lemma call of the form `Load(out, A, SZ) ==
   Load(kp, A, SZ)` from the same for its input, A = `RealAddr(r1_0 - K)` passed as an expression
   (§13, spelling):
   - `Env`: `KeepEnv`, from `StackKeepX` (A is on the stack: bounds on r1_0 - h1);
   - a frame store at r1_0 - j: `KeepFrame`, from the constants j, n, K, SZ (pcvr checks they are
     disjoint, else an error);
   - any other store at ra: `KeepStore`, whose precondition `Apart(ra, n, A, SZ)` is the routine's
     obligation (a store to the crypted view: selector 3 against the stack's 1);
   - a call: `KeepCall` (or `KeepCall2` with a second hole), from the callee's `StackKeepX` outside
     its holes; its precondition `Clear(c_lo, c_len, A, SZ)` is asserted as for a live slot (§11).
A load of the cell after AT then sees `Load(mem, A, SZ) == Load(kp, A, SZ)` and, by the load at
AT, the register it read there. Nothing is assumed: every fact is a lemma call with its
preconditions checked. A memory φ at a join takes the fact from each incoming edge (as hints, §12).
Implemented 2026-12-03 (`keep K SZ AT`; lemmas `KeepEnv`, `KeepCall`, `KeepCall2`, `KeepStore`,
`KeepZero` in `lib/Lift.dfy`; loop headers dominated by AT get the fact as an invariant). `keep K
SZ AT TO` stops carrying the fact at the instruction TO and in every block reachable from TO's
block (0x48: the header's total, checked at `0x2d164` and read again at `0x2d1c4`, before SHA-1).

### 16. Small additions (2026-12-03)
- `callas PC NAME`: the contract of the call at PC, where several share the callee's entry (memcpy
  into the frame, `MemcpyF`, or elsewhere, `Memcpy`; memset of a 64-bit count, `MemsetA`).
- Contract entries are mapped like routine entries (`ea_of`), so far code may call a contract
  directly (`ShaD` at `0x22db8`).
- The live slots' `Clear` facts after a call are one `assert` each, not one conjunction: on
  `0x2d7a8` (ten facts, each proved at once alone) the conjunction timed out (probes 2026-12-03).
- A store's guarantee goal (StoreOK, StoreV, FrameStore, RangeStore) ends its assertion batch
  (`SPLIT_GUAR`). Conjoined with the store's frame and Kept goals, `0x31c70`'s store at `0x31e58`
  cost 35-40M under three random seeds and 692M (a time-out) under the fourth; split, 13-24M and
  2M under all four. Corpus runs 3 and 4 had each hit a time-out of this kind in that routine.
- At a call whose contract hole is `RealAddr(r1 ...)` and whose routine hole is `RealAddr(Y)`,
  pcvr emits `HoleInStack(h1, X, c_len, Y, hn)` (platform/Hv.dfy): KeptCall's quantified
  containment over RealAddr, proved once from EA arithmetic. Left to Z3 at each call it was
  heavy-tailed (`0x2d520` at `0x2d570`: 1.6-2.4M under four seeds, 164M and 360M under two; with
  the lemma, 2.5M). The lemma itself costs 6-12M under six seeds.
- `stack2` (an assumed contract whose requires put its second hole in the caller's frame): the
  call states that hole's containment by `HoleInStack` too. On `0x29968`'s memcpy (`0x29a3c`) the
  quantified containment of the second hole cost 593M.

### 17. Obligation classes removed for 0x71 (2026-12-04)
Each found on `0x29968` (`KRead`), `0x29838` (`Xlate`) or `0x31c70`, by the time-out procedure
(per-goal `split_here` cuts, seed sweeps, the .bpl). Costs are Z3 resource counts.
- **Lemma preconditions over call arguments.** A lemma's `requires` is checked on the call's
  argument variables, not on the caller's terms. For bit-vector arithmetic Z3 rebuilds the
  circuits over the new variables and must prove them equal to the caller's: `HoleInStack`'s
  last precondition cost 139-240M at `0x29a3c` even with the identical fact asserted just
  before (as an `assert`, 0.1M; with `var` bindings, 51M; a lemma taking a `bool`, 0.3M). So
  `HoleInStack` requires the opaque `StackHoleOK(h1, x, n, y, m)`, which the call site proves by
  `reveal`, instantiating the arithmetic on its own terms (1.6M); the call matches it by
  congruence (0.3M). The arithmetic is also asserted plainly before (cheap on the caller's
  terms), since goals after the call use it: hidden, `0x3d`'s live-slot `Clear` goals after
  AesBlock (`0x56f4`) failed. Contracts' own preconditions are of the same kind; `MemcpyF`'s cost 30-59M
  there, with hints. Not changed yet.
- **Containment as a quantifier at the call.** `KeptCall`'s containment of the callee's hole is
  the opaque `HoleIn` (`KeptCallH`, `KeptCall2H`), which `HoleInStack` ensures or, for a hole
  off the stack, `HoleInQ` proves as before. As a quantifier it cost 193M at `0x29a3c`, though
  `HoleInStack` had stated it.
- **A call's preconditions and what follows it, apart.** pcvr ends the batch after the call
  (`SPLIT_GUAR` before `KeptCall`). At `0x29888` the batch cost 28-123M by seed; split,
  1M and 3-17M.
- **The spec's postconditions apart.** At a return, each postcondition that comes from the spec
  (the ghost, `ensures`, `keepst`) is its own batch, after the frame's. `0x31c70`'s exit cost
  11-159M by seed, each goal at most 38M alone; split, 27-52M at worst.
- **Bounded sums.** `Room` and `RoomIn` (lib/Lift.dfy) prove once the bounds of a copy at offset
  k + (a - r) of a buffer with r of its a bytes left; in the routine, Z3 bit-blasted them (up to
  181M per goal at `0x29a3c`). `AddSubBack` likewise.
- **Platform lemmas: hide what passes through, give arithmetic its own lemma.** With the 0x80
  and 0x4000 cells, `StoreOKWiden` (470M) and `BufSub` (384-430M) timed out in the corpus.
  Z3 unfolded predicates the proof only carries over (`StoreT`, `Stable`, `Boot`, `StackR`,
  `RangeOwnedE`), and kept a lemma's later arithmetic in every batch as assumptions, even after a
  `split_here` (a trivial `assert` cost 72-206M beside it, 0.01M alone). Now `hide` in the
  lemma, one lemma per case (`InHoleWiden`, `WidenArith`; `OwnedSub`, `FreeSub`), each
  0.01-183M. Named operands with the helper inside `assert ... by` cost 20M; AddLt applied to
  the expressions, 67-85M (the binding class above). Platform.dfy now runs under the routines'
  resource cap (corpus.py), the time limit a backstop.
- `KRead` also needs `isolate` (each goal its own batch, all cheap) and `check 0x29a38 false`:
  for a read (r7 != 0, its requires) the write-to-kernel arm is dead, proved once there.

### 18. `keepst`: a value kept across calls that Kept does not cover (2026-12-04)
`Kept` keeps the stable, boot and stack bytes, so no contract says that another HV cell is
unchanged. `0x2bca8` checks the shim table's count (§4.9 of SPEC.md: JT) at `0x2bce8`, calls
five routines, reloads it at `0x2bdcc` and stores count + 1: it needs the count unchanged.
- `TKeep(own, m, m')` (platform/Hv.dfy): if `own` holds 0x6920 (0x80), the count's two bytes
  are the same. `Env` ensures it, a consequence of `Rely` (lemma `RelyTKeep`, verified); the
  store lemmas export it (`StoreInv`, `ZeroInv`: the count is never `StoreT`).
- `keepst` in a spec: the postcondition `TKeep(own_0, mem_0, mem)` and, at each loop head, the
  invariant. Proved for a routine; for an assumed contract, part of A11 (SPEC.md). It is not one
  of the spec's `ensures`, which name memory and so would bar callers with lifted slots (A13):
  TKeep names no stack byte.
- Used by `0x29968` and its callees, `0x398`, and the contracts `MemcpyF`, `AesKeyD`,
  `AesBlockD`. A general form (every routine without value-checked stores keeps the V cells it
  owns, computed over the call graph) waits for a second instance.

### 19. Dafny's refreshed type inference, and the machine's resources (2026-12-04)
H36 (0x36, 1 MB of Dafny, about 34000 untyped literals in one method) never reached Z3. Even
`dafny resolve` alone ran for more than 15 minutes, against 5 s for H3d. Dafny 4's default type
inference solves a method's constraints together, so its cost grows faster than the method's
size. With `--type-system-refresh`, H36 resolves in 18 s.
- The flag changes the front end only. The Boogie program printed (`--bprint`) for H71 (44566
  lines), H3d (71259) and tests/Platform.dfy with `--verify-included-files` (44647) is
  byte-identical with and without it. Every generated file of the corpus resolves under it.
- run.sh passes the flag for every run. The alternative, giving every literal a type in the
  emitter, would grow each file and change nothing the solver sees.
- Resources: the machine has 128 GB and 32 cores. run.sh caps a lone run at 112 GB (MEM) and
  each Z3 process at 8 GB (ZMEM). tests/corpus.py verifies JOBS = 4 routines at once, each with
  CORES = 8 solvers and 112 / JOBS GB. The verdicts do not depend on the load: each goal is
  capped by Z3's resource count, and the time limits are only a backstop.

### 20. Cut points: one routine, several Dafny methods (design, 2026-12-04)
**The problem, measured.** With §19, H36 still never reaches Z3. Its Dafny method becomes one
Boogie procedure of 310788 lines, with about 50000 locals and 448 `if`s: every lemma call has its
own argument temporaries, and every loop has a copy of each variable in scope. Boogie's work
before the first goal grows as the cube of the procedure's size:
- Prefixes of H36 (cut after 25% / 50% of the lines, then `assume false`) take 44.9 s / 359.8 s.
  Doubling the size costs 8 times as long; 75% and 100% did not finish in 10 minutes.
- Neither `isolate_assertions` (without it: also more than 20 minutes) nor the abstract domain
  (`/infer:t`: no faster) is the cause.
- Where the lines go: 120000 are lemma calls, 86000 of them `Env`, `KeptEnv` and `KeepEnv` (one
  each per instruction). 69000 are asserts (about 1500 are a call's live-slot `Clear` facts),
  59000 are local declarations.

Shrinking the emission (merging the three per-instruction lemmas, one predicate for a call's
live slots) might save a third. That brings the 48 minutes this step would take on the full
routine down to about 14. A routine has to be verified in pieces.

**Cut points.** A cut is a loop header without a back edge (Floyd's cut points). `cut ADDR` in a
routine's spec makes the code from ADDR on a Dafny method of its own, `R_ADDR`. Code reachable
from several pieces (0x36's error exit 0x4f18 and the epilogue) is emitted in each piece.
- The routine's method runs to ADDR, calls `R_ADDR` with its live state, returns what it returns.
- Parameters of `R_ADDR`: the entry values (`h1`, `r1_0`, `mem_0`, `SRR0_0`, ...) and every SSA
  value the code from ADDR uses but does not define (registers, lifted slots, `mem`, `own`, the
  `kp` snapshots), under their own names. The code from ADDR is emitted unchanged.
- Its postcondition is the routine's, verbatim: the entry values are parameters, so no
  transitivity lemma (of `MemPost`, `ExitOK`, `Kept`) is needed.
- Its precondition is what crosses the cut. Unlike a Dafny loop, which keeps every fact about
  the variables it does not assign, a method knows only its `requires`:
  1. the routine's own preconditions, over the entry values;
  2. what a loop header gets automatically (the code above, "loop invariants"): `MemPost` and
     `TKeep` of `mem`, the active keeps' invariants, the register masks and frame facts;
  3. each parameter's definition when it is an expression over other parameters (r1 = r1_0 -
     0x350, an address formed from a slot);
  4. the branch conditions of the `If`s that dominate ADDR (the checks already passed);
  5. the spec's `invariant` lines under `cut ADDR`, as for `loop ADDR`: facts about the values
     of calls and loads (`CView` of the view from `KPage`, offset + remaining = S, bounds on
     the size).
- Obligations: at the call, the precondition, one goal per conjunct (`isolate`): items 1, 3
  and 4 are immediate, 2 is proved as at a loop's entry, 5 as a loop invariant's entry. In
  `R_ADDR`, the usual goals of its code.
- Soundness: `R_ADDR` is verified against its contract and the call against its precondition.
  That is Dafny's ordinary modular rule; no new trusted piece.

**For 0x36.** Cuts at the stage checks 0x4540 (magic 0x302), 0x47a4 (0x342), 0x4a48 (0x343),
0x4b70 (0x344) and 0x4d28 (0x345) give six pieces of 15-20% of H36 each: about 45 s each before
the first goal, by the prefix measurements. The other far handlers (image loader, DVD
authentication) are probably as large, and get the same treatment.

**The probe** (H3d cut at 0x5688, after its helper 0x5348 returns; known unknowns 1 and 2):
- Without item 5 the cut's method failed 6 goals, all about r1. Its value there is a φ (the
  helper's returns join): a φ has no definition to carry (item 3), so its facts are item 5, as at
  a loop header. With `invariant r1 == r1_0 - 0x220` every goal of the cut's method verifies.
- The call's preconditions are one batch even with `isolate_assertions` (37 of them, with 52
  definite-assignment checks): 400M, out of resource. pcvr asserts each fact before the call, a
  goal of its own, so the call's batch has only facts already proved. The facts name the cut's
  parameters, so those are never inlined in any method (the inlining is recomputed to a
  fixpoint without them).
- A mask fact spelled `x & !0xff == 0` cost 648M; spelled as the contracts and the loops spell
  it, `x & !Mask(1) == 0`, 8M: Z3 then has the very terms the paths' facts state.
- Then H3d with the cut verifies: 113 goals, 38 s, the largest 64.6M. The call passes 30 values
  at no visible cost (unknown 2).

**For 0x36** (unknown 3): r1 is r1_0 - 0x350 from 0x42e0 on. The view KPage returns is kept only
in its slot (r1 + 0x70, `sl_m2e0`): stage 2 reuses r21 (0x47ec) and 0x4a10 reloads it. The
buffer's size is the header word at r1_0 - 0x194, which `keep` holds. RmiSet changes LPCR's bit 1.
Each cut's invariants: `r1 == r1_0 - 0x350`, `(LPCR ^ LPCR_0) & !0x2 == 0` and
`CView(sl_m2e0, Load(mem, RealAddr(r1_0 - 0x194), 4))`.

**Built (2026-12-04).** Findings while wiring 0x36:
- One file per method. A Dafny run puts every procedure of its file through Boogie's front end,
  even with `--filter-symbol`: six H36 methods in one file took more than 20 GB per run and about
  16 minutes before the first goal. pcvr now writes `NAME_P.dfy` (the routine's shared
  definitions), `NAME.dfy` (the head) and `NAME_cADDR.dfy` (each cut's method, printed as
  `NAME_cADDR: cut of NAME`; tests/corpus.py verifies each as a routine). Expected failures are
  listed under the piece that has them.
- 0x36 calls Rc4 at 0x43a8 on its own frame (the hole covers r1 - 0x70), which held the kept
  size word at r1_0 - 0x194. The contract `Rc4H` (bootldr.pcvs) is Rc4's with the hole narrowed
  to the buffer it is given, `[r3, r3 + r4)`, as SPEC A11 states Rc4 stores ("only in [buf,
  buf + n)").
- HmacShaH reads its two stack arguments in memory: the keeps for them start at the step after
  each store, with `FrameLoadEnv` there, not at the store itself (KeepStore of the stored cell
  is not a fact, the cell changes).
- A `keep` inside a loop (0x36's HMAC over the caller's data, 0x4e10): its fact was carried
  nowhere past the capture's own block, as every block reachable from TO counted as "after" it,
  the loop's body too. The blocks after TO now end at a new capture. (Which keeps are active only
  decides which lemmas are called; each call is checked, so the choice cannot be unsound.)
- The cursor facts are spec invariants at each cut (item 5): a stage's offset and the bytes left
  (their sum is the size word N), from which `CViewBuf` gives each far callee its sub-range of the
  view. Two more cuts, at the shared tail of stages 1 and 2 (0x48f8) and at the error exit
  (0x4f18), take the code the pieces had duplicated.
- Measured on the head (one goal per fact, `--filter-position`): every bound for Obf's view range
  cost at most 4M, but `Load(mem, size word) == r27` 175M and failed. A 4-byte Load's upper bits
  are zero only by unfolding Load into its bytes; stated once right after the load, about the
  keep's snapshot (`Load(kp0, ...) == r27`), it is a substitution everywhere after.
- The cursor invariants are spelled as `CViewBuf` takes them (`k <= N`, `m <= N - k`), and each
  hint asserts the two bounds before the call (a call's preconditions are one goal).
- Masks (item 5) only for parameters without a carried definition: `sl & !Mask(4) == 0` timed out
  at 300 s although its definition was `x & 0xffffffff`.
- Goals after a join are the costly kind. 0x36's cursor facts at the cut after stage 3's join
  (`0x4b34`) timed out (>286M) even when each path stated them syntactically; the LPCR
  postcondition at the error exit, reached from many checks, ran out of resources at 400M
  though the callee's postcondition is the same formula. A probe of one such goal: Z3's case
  split 1 (random, run.sh's) and 3 (relevancy) time out, 0 takes 107M. Not a setting to change for
  all routines, but a reason for more cuts: at a join whose tail carries facts (`0x4b34`) and at
  the error stubs (`r31 := code; b 0x4f18`, ten of them), each path then checks the cut's facts
  before it joins. The calls add a few hundred goals per piece (each fact a goal), cheap ones.
- Facts are cheapest asserted where their registers take their last values: at a cut the same
  terms then match. Across ring identities (`r31 - V` for `r26 + 0x20`) Z3 bit-blasts.
- A cut's method checks each `requires` for well-formedness: 194 lines and several thousand
  goals in a 0x4d3c-sized piece, each cheap (0.5 s).
- Z3 does not unfold `Load` in a method this large: the head's `Load(kp0, N's address, 4) ==
  r27` (r27 the 4-byte load's value, masked) failed until `Load4Low` (`platform/Hv.dfy`) gave
  the 4-byte load's upper word as 0. N is spelled through the keep `kp0` (the memory at the
  load), so that every cut's N is the same term whatever the stores in between.
- The no-wrap of a sub-range of a stage (`CViewIn`, `StageBound`) and the step from one stage
  to the next (`StageNext`) are lemmas in `platform/Hv.dfy`, proved once in a small context. At
  each use the arguments are the registers, and `StageNext`'s conclusions are spelled as the
  code computes the next values (`len - 0x20`, `len + a`, `l - len`, `p + 0x20`), so the cut's
  facts follow by matching. Asserted in the method, the same facts timed out (240M, 260M).
  Matching alone is not enough after a join: with the lemma in context the facts at the call
  to `0x48f8` took 43M to 190M, after the join of the HMAC's key choice and a loop. Cuts at
  those joins (`0x4634`, `0x4800`) carry the lemma's conclusions over the registers there.
- Matching is up to Z3's simplifier. With r31 := r30 + 0x20, the cut's `r25 <= N - (r31 - V)`
  ran out at 200M to 400M in pieces where every other fact took under 16M, though StageNext
  gives `r25 <= N - ((r30 + 0x20) - V)`. A probe in steps: the two bytes-left terms are equal
  at 0.3M, yet `a <= x` from `a <= y` and `x == y` ran out at 100M (Z3 cancels the equality
  between sums, so it no longer joins the atoms, and bit-blasts). As a lemma's conclusion the
  step is the goal's atom: `LeEq(a, x, y)` (`platform/Hv.dfy`), called where r31 is set
  (`0x4680`, `0x484c`). In a probe, mind that a labelled `assert L: e` is hidden afterwards;
  only `reveal L` brings it into the context.
- Even an exact match was not cheap: at the call to the cut `0x4800` the fact `len - 0x20 <=
  N - ((p + 0x20) - V)`, StageNext's own conclusion with the same arguments, cost 157M asserted
  right after the lemma and 253M at the call (the Boogie terms identical, checked in a tiny
  file, where it is instant). In a large method Z3 searches for bit-vector atoms rather than
  matching them. So the cut's facts are one opaque atom, `StageFacts(V, N, p, len, next, left)`:
  StageNext concludes it, the cuts `0x4634` and `0x4800` take it as their invariant, and the
  check at the call is the match of one uninterpreted application (c4718's largest goal 253M to
  57M). The cut's method unpacks it at its entry with `UnpackStage`, a lemma: a `reveal` in a
  hint is scoped to the hint's block, and the facts were gone after it. The cost moves there:
  LeEq at `0x4680`/`0x484c`, its premises now the lemma's conclusions, took 207M and 135M, and
  H36_c4634's largest goal 395M in the corpus run of 2026-12-05: below the 400M cap, but too
  close. Open: carry the facts past `0x4680`/`0x484c` as an atom too (the next cut's).
- The head alone (10526 goals) took more than 56 GB at 12 cores and was OOM-killed, with or
  without `/restartProver`: the memory is Dafny's own, growing with the goals done. Split at
  `0x441c`, right after the view is built: its facts r27 = N (the hint at `0x434c`) and
  0x80 <= r27 (the check at `0x4358`, about an earlier SSA version of r27, so not carried).
- Memory: each solver process holds the method's conditions, so a piece's memory grows with
  cores (H36_c4b90 OOM-killed at 37 GB with 10). run.sh runs Boogie with `/restartProver`, a
  fresh Z3 per condition: H36_c4718 took 10 GB at 12 cores with it, 20 GB at 8 without. It does not
  make costs repeatable: c4718's fact took 247M, over 400M and 253M in three runs, c4634's
  largest goal 207M and 395M in two.

### 21. Verification cost: what pcvr decides, small methods, batched queries (2026-12-07)
A full corpus had grown to ~4 h on 2 x 12 cores (~16 h on the reduced machine of 8 cores). Per-goal
logs (`--log-format json`) of KeyHmac, FMake and H41, and CPU sampled per process, located the cost.
Z3's search was a small part throughout; the time was fixed costs paid per query and per method:
- **A fresh Z3 per query** (`/restartProver`): each re-read the background. Off, FMake took 211
  instead of 410 core-seconds at 6 cores, same verdicts (resource counts 133M vs 136M in all).
  run.sh now restarts only with `RESTART=1`.
- **Boogie's work per method before the first goal**, single-threaded, grows faster than the method:
  one goal of FMake (608 generated lines) took 22 s, of H41 (1601) 163 s (110 s of it pruning:
  `/prune:0` 51 s, but every query then carries all axioms; FMake: 158 instead of 94 s). §20 saw
  the same on H36.
- **Every query re-reads the whole method.** With `isolate_assertions` each assertion is a query of
  the whole method: H41's mean goal took 1.34 s uncut, 0.48 s in pieces of a third of the size.
- **Goals that are not questions:** constant conversions, shift amounts, split points, facts
  asserted twice.

The changes, each measured on these routines with the same verdicts:
1. **Stack geometry decided by pcvr** (SPEC A17). The stack analysis knows r1 at each call as
   entry r1 + c (`slots::promote` returns it). With the routine's hole at a constant offset
   (`RealAddr(r1_0 ± c)`, or from h1 with r1 - h1 fixed by the requires, `Contract::r1h1`) and a
   callee's hole `RealAddr(r1 ± c)` of constant size, pcvr checks containment and disjointness as
   integers and emits `HoleIn`, `Clear`, `N_Args` and the lifted slot's address as assumptions;
   else the goals as before. Each method asserts `HoleInStk` once.
2. **Environment steps only where observable.** An instruction that touches only registers, its
   lifted slots and its frame commutes with the other threads' steps (they keep this thread's
   stack), so the step after it merges with the next (Lipton's reduction; `Rely` and `StackKeepX`
   compose: `EnvMerge`, lib/Lift.dfy). `bb::env_points` keeps a step after the entry, after loads
   and stores of other memory, calls, lock steps and unmodelled operations, and before an
   instruction whose hint names `mem_pre`. Corpus: 11866 -> 2055 steps.
3. **No conversion or shift-amount goals.** A constant is a bare literal where an operand types it,
   else a typed let `(var c_: bv64 := C; c_)` (probe/letk.dfy: no goal; `(C as bv64)` was one each,
   65241 in the corpus). A shift by a constant k is a divide or multiply by 2^k (`ops::shr_k`,
   `shl_k`; two goals each before; exact, probe/shiftk.dfy proves all 128 cases). `1 as bv64` in
   the compare templates is the constant `B1` (lib/Pcode.dfy).
4. **Automatic cut points** (`cutplace.rs`; `PCVR_CUT_EVERY`, default 60 instructions, routines of
   120 or more). Bottom-up over the instructions: an instruction's region is itself and its
   successors' regions up to the cuts, the code its piece holds (shared exits included); when it
   reaches 60 and the instruction is a block start in no cycle and not a loop head, it is a cut.
   Spacing 40 made larger files (each cut carries facts: H39's pieces over 1100 lines); 60 gives
   255 files of at most ~1000 lines (Refill: its loops are not cut).
5. **What crosses a cut, carried without spec lines.** Besides items 1-5 of §20:
   6. a value a call above defines: the callee's postconditions, as `NAME_Ens(args, results)`, a
      predicate every contract now has (the conjunction of its `ensures`). The head proves it from
      the call's own ensures (`by { reveal NAME_Ens; }`). Followed through `own` (a lock taken
      above), not `mem` (that would pull in every call).
   7. a φ whose operands all reach one earlier value v through copies, calls that keep it (`own`:
      no `ghost` line; a register: `saves`) and other such φs: `x == v`.
   A cut no longer assumes `own == own_0` (false once a lock is taken above it); a `ghost` line
   still states it. Each carried fact is a precondition of the piece, which the call checks: no
   new trusted step. H41's hand cuts first failed 20 goals, all facts of Lock and HPage; with 6
   and 7, none, and with automatic cuts none, without the spec's `invariant r1 == ...`.
6. **Batched per basic block.** In small pieces `isolate_assertions` only multiplies the fixed cost
   per query: H41_c5e6c took 118 s (609 queries, ~300 core-s) isolated, 17.5 s (26 queries, 16
   core-s) per block, 171 s as one query. H41's `isolate` is gone; the other specs' stay (each
   from a measured blow-up), and isolated the split points (`{:split_here}`, 507 trivial queries of
   H41's 3630) and the cut facts asserted before the call it checks anyway (499) are not emitted.
7. **The verdict cache** (tests/corpus.py): a routine is re-verified only when its fingerprint (its
   file, everything it includes, run.sh, the limits) changes. Time-outs are not cached; `FULL=1`
   ignores it. Expected failures compare by routine and pc, not by piece.

H41 in all: 840 s uncut (2213 goals, the largest 255.8M) -> 71 s in seven automatic pieces, three
at a time on 4 cores each. Tried and dropped: lemma preconditions as implications (KeyHmac 29 ->
49 s); a whole piece as one query (above).

## What `pcv.py` features carry over

All of them: the spec language (minus `slots`, plus slot names in invariants), `frame`, `writes`,
`saves`, `inline`, `hint`, `carry`, `reveal`, `ghost`, `calls`, `OwnNext` at 0x1bc/0x1e8, the
per-conjunct exit checks, the path cap, `--isolate` and `--split`. The operation table of
`inline_ops.py` becomes one `match` in `emit`.

## Layout

```
pcvr/                           cargo crate (deps: serde, serde_json only)
  src/main.rs                   arguments, driver
  src/pcode.rs                  Program, loading
  src/spec.rs                   .pcvs parser → Spec
  src/ir.rs                     IR types
  src/lift.rs                   P-code → Cfg
  src/stack.rs  src/slots.rs    the analysis and the promotion
  src/ssa.rs  src/opt.rs  src/structure.rs
  src/emit.rs                   Dafny text
tests/ (repository root)        corpus.py, expected.txt; mutants.py, mutants.txt
```

## Known unknowns (settled by tiny probes before wiring)

1. **Slot fields in `St`.** Do slot variables as `St` fields and the asserts `ea == s0.r1 + k`
   stay cheap? Probe: the a854 epilogue with six slot loads.
2. **`OutSlots` with six `Disj` terms per access.** Answered: no. The `ids` access timed out at
   10 s. Replaced by one `Apart` against the whole frame (see the obligations above).
