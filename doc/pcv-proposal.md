# PCV: Verifying P-Code Lifted Binaries with Dafny

*The original proposal for this verifier, kept as written. Where it differs from the translator as
built, [pcvr-design.md](pcvr-design.md) describes what exists, and [SPEC.md](SPEC.md) §2 lists what is
trusted.*

Status: draft
Working name: `pcv` (placeholder)

## 1. Summary

PCV verifies properties of binary programs, including privileged system code, by translating Ghidra raw P-Code into annotated Dafny methods. Users write contracts and loop invariants in Dafny expression syntax, keyed to binary addresses. They also write a platform model (address translation, privileged instructions) as Dafny functions. Dafny and Z3 discharge the proof obligations.

The design goal is that the human-maintained artifacts are specifications, not proof scripts. Users should be able to read and review everything they are asked to trust.

## 2. Goals

1. Prove functional and safety properties of machine code lifted by Ghidra, for any ISA that has a SLEIGH spec.
2. Model privileged semantics (paging, control registers, MSRs, privileged instructions) in a readable, imperative-looking style.
3. Keep user-written material small and readable: contracts, invariants, a platform model, and a library of named lemmas.
4. Make verification fast and stable enough for routine CI use.
5. Survive re-lifting: a rebuilt binary must not destroy user specs.

## 3. Non-goals

- Validating SLEIGH specs against hardware. SLEIGH is assumed correct; checking it is out of scope.
- Foundational (kernel-checked) proofs. Trusting Dafny, Boogie and Z3 is accepted.
- C, or any C-based tooling, anywhere in the pipeline.
- Concurrency, weak memory models, interrupts arriving mid-sequence, DMA and device side effects (initially).
- Self-modifying code.
- Floating point (initially).

## 4. Trust base

Accepted as trusted:

| Component | Notes |
|---|---|
| SLEIGH spec for the target | Assumed correct |
| Ghidra export | Raw P-Code only, never decompiler (high) P-Code |
| PCV translator | Kept simple; output is human-readable |
| `Pcode.dfy` op semantics | Small, written once, auditable |
| Platform model | User-written; the main modelling risk |
| Dafny, Boogie, Z3 | Accepted |

Not trusted: anything an LLM or human writes inside proof bodies. Dafny checks those.

## 5. Architecture

```
Ghidra (headless script)
   |  export.json: raw P-Code per instruction, CFG, functions,
   |               register table, userop names
   v
pcv translator
   |-- reads specs/*.pcvs    (contracts, invariants, hints keyed by address)
   |-- emits gen/*.dfy       (one method per binary function)
   |-- emits gen/srcmap.json (Dafny line -> binary address)
   v
Dafny, with libraries:
   lib/Pcode.dfy      P-Code op semantics          (written once)
   lib/Memory.dfy     opaque memory + lemmas       (written once)
   platform/*.dfy     Translate, userops, ABI      (per platform)
   lemmas/*.dfy       shared semantic lemmas       (grows over time)
   v
pcv verify  ->  results mapped back to addresses and instructions
```

Users never edit files under `gen/`.

## 6. Export format

A Ghidra script emits one JSON document per binary.

```json
{
  "arch": "x86:LE:64:default",
  "registers": [
    { "name": "RAX", "offset": 0, "size": 8 },
    { "name": "EAX", "offset": 0, "size": 4 },
    { "name": "AL",  "offset": 0, "size": 1 }
  ],
  "userops": [ { "index": 0, "name": "invlpg" } ],
  "functions": [
    {
      "name": "read_inc",
      "entry": "0x401000",
      "blocks": [
        { "start": "0x401000", "succ": [] , "instructions": [
          { "addr": "0x401000", "len": 3, "asm": "MOV RAX, qword ptr [RDI]",
            "pcode": [
              { "op": "LOAD", "out": ["unique", "0x100", 8],
                "in": [["const", "0x1b1", 8], ["register", "0x38", 8]] },
              { "op": "COPY", "out": ["register", "0x0", 8],
                "in": [["unique", "0x100", 8]] }
            ] }
        ] }
      ]
    }
  ]
}
```

Requirements:
- Raw P-Code exactly as produced by SLEIGH for each instruction.
- Varnodes as `[space, offset, size]`.
- Full register table, including overlapping sub-registers.
- Function boundaries and the basic-block CFG as computed by Ghidra. The CFG is a hint: the translator checks it against the branch ops.

## 7. Translation

### 7.1 Machine state

The generated `Machine` datatype has one field per canonical register, plus memory and platform state.

```dafny
datatype Machine = Machine(
  RAX: bv64, RBX: bv64, /* ... */ RIP: bv64,
  CF: bool, ZF: bool, SF: bool, OF: bool, /* ... */
  CR0: bv64, CR3: bv64, CR4: bv64, /* ... */
  mem: Mem,                // opaque, see 8.2
  plat: PlatformState      // MSRs, descriptor tables, etc.
)
```

- **Canonical registers** are the maximal non-overlapping registers in the register table. The translator maps every register varnode to its canonical register plus a bit extract (for reads) or insert (for writes). A varnode spanning two canonical registers is a translation error.
- **`unique` temporaries** become Dafny `var` locals scoped to their instruction. They never appear in `Machine`.
- **`const` varnodes** become bit-vector literals of the varnode's size.

### 7.2 Operations

Each P-Code op becomes one assignment using a function from `Pcode.dfy`. Supported initially:

- Data movement: `COPY`, `LOAD`, `STORE`, `PIECE`, `SUBPIECE`
- Integer: `INT_ADD`, `INT_SUB`, `INT_MULT`, `INT_DIV`, `INT_SDIV`, `INT_REM`, `INT_SREM`, `INT_NEGATE`, `INT_2COMP`, `INT_AND`, `INT_OR`, `INT_XOR`, `INT_LEFT`, `INT_RIGHT`, `INT_SRIGHT`, `INT_ZEXT`, `INT_SEXT`
- Comparison and carry: `INT_EQUAL`, `INT_NOTEQUAL`, `INT_LESS`, `INT_SLESS`, `INT_LESSEQUAL`, `INT_SLESSEQUAL`, `INT_CARRY`, `INT_SCARRY`, `INT_SBORROW`
- Boolean: `BOOL_AND`, `BOOL_OR`, `BOOL_XOR`, `BOOL_NEGATE`
- Bit counting: `POPCOUNT`, `LZCOUNT`
- Control: `BRANCH`, `CBRANCH`, `BRANCHIND`, `CALL`, `CALLIND`, `RETURN`
- `CALLOTHER` (see 7.5)

Any other op is a translation error naming the instruction. Floating point ops are added later if needed.

Multiplication, division, remainder and variable shifts are emitted as calls to opaque functions with lemmas, to keep bit-blasting under control.

### 7.3 Flags and dead code

P-Code computes every flag for every arithmetic instruction. The translator runs a liveness analysis on flags and temporaries, within and across blocks, and omits assignments whose results are overwritten before being read. Liveness at function exits is determined by the function's contract and the ABI (flags are normally dead at return).

### 7.4 Memory access

`LOAD` and `STORE` on the `ram` space become calls to platform-mediated access functions:

```dafny
function VLoad64(m: Machine, va: bv64): bv64
  requires Accessible(m, va, 8, Read)

function VStore64(m: Machine, va: bv64, v: bv64): Machine
  requires Accessible(m, va, 8, Write)
```

`Accessible` is defined by the platform model through `Translate` (section 8.3). It covers every byte of the access, so accesses that cross a page boundary are handled. As a result, Dafny automatically generates a "no fault" obligation at every memory access.

Instruction fetch is not translated per instruction. Instead, every generated method carries the global invariant `CodeIntact(m)`: code pages are mapped to the expected physical bytes and are not writable by the program. Every store must preserve it.

### 7.5 CALLOTHER

`CALLOTHER` with userop name `n` becomes a call to `Platform.UserOp_n(m, args)` if the platform model defines it. If not, the translator emits `assert false;` with a comment naming the userop and instruction. The user must then either model the userop or prove that the instruction is unreachable.

### 7.6 Intra-instruction control flow

`BRANCH` and `CBRANCH` with a `const`-space target are relative jumps between P-Code ops of the same instruction.

- **Forward branches** become nested `if` statements.
- **Backward branches** (for example, x86 `REP` prefixes) become an instruction-level loop. These need either a user invariant at that address or, preferably, a library summary for the instruction (for example, `RepMovsb` specified as a block copy) that the translator uses in place of the loop.

### 7.7 Inter-instruction control flow

- **Reducible CFGs** are rebuilt as structured code: natural loops become `while` loops anchored at the loop-head address, and other edges become `if`/`else` nesting.
- **Irreducible CFGs** fall back to `while true { match pc ... }` dispatch, with a single invariant written as a case split on `pc`.
- **`BRANCHIND`** (switch tables, computed jumps) requires a spec giving the target set. The translator emits `assert target in {...};` and then dispatches on it.

### 7.8 Calls and returns

- A direct `CALL` to a lifted function becomes a call to that function's generated method. Callers use only the callee's contract (modular verification).
- The return-address push and stack-pointer adjustment remain explicit in the P-Code. The platform ABI library provides contract helpers such as `ReturnsTo(m0, m)`, `CalleeSaved(m0, m)` and `StackBalanced(m0, m)`.
- `CALLIND` requires a spec listing the possible callee functions, or a function-pointer contract that every candidate satisfies.
- Calls to functions without a contract are translation errors.

### 7.9 Termination

Loops require a `decreases` clause by default. A function can be marked `nonterminating` in its spec, for example scheduler or idle loops. It is then emitted with `decreases *`, giving partial correctness only, and Dafny propagates that requirement to its callers.

### 7.10 Generated code example

For `mov rax, [rdi]; add rax, 1; ret`:

```dafny
method F_read_inc(m0: Machine) returns (m: Machine)
  requires CodeIntact(m0)
  requires Accessible(m0, m0.RDI, 8, Read)          // spec
  ensures  CodeIntact(m)
  ensures  m.RAX == VLoad64(m0, m0.RDI) + 1         // spec
  ensures  CalleeSaved(m0, m) && ReturnsTo(m0, m)   // spec
{
  m := m0;
  // 0x401000: MOV RAX, qword ptr [RDI]
  var u0 := VLoad64(m, m.RDI);
  m := m.(RAX := u0);
  // 0x401003: ADD RAX, 1   (CF, OF, SF, PF, AF dead)
  m := m.(RAX := m.RAX + 1);
  // 0x401007: RET
  m := Ret(m);
}
```

## 8. Libraries

### 8.1 `lib/Pcode.dfy`

Pure functions giving the semantics of each supported op over `bv8`, `bv16`, `bv32` and `bv64` (and other widths on demand). Each function documents the corresponding Ghidra P-Code definition. Nothing in this file is opaque except the expensive arithmetic in 7.2.

### 8.2 `lib/Memory.dfy`

Physical memory is an opaque type:

```dafny
type Mem(==)
function PLoad64(mem: Mem, pa: bv64): bv64
function PStore64(mem: Mem, pa: bv64, v: bv64): Mem
// plus 8/16/32-bit variants
```

Proved once and used everywhere:
- Load after store to the same address returns the stored value.
- Load after store to a disjoint range is unchanged.
- Equivalence of byte, word and quadword accesses for aligned and unaligned overlaps.
- Range-based framing: a store outside range R preserves all loads inside R.

Program proofs never see the representation of `Mem`.

### 8.3 Platform model (`platform/*.dfy`)

User-written, in the imperative-looking style of Dafny functions (`var` chains and `if`/`else`). The interface the translator relies on:

| Item | Purpose |
|---|---|
| `Translate(m, va, acc): Result<bv64>` | Virtual-to-physical translation; reads `CR3`, `CR0`, `CR4`, etc. from `m` |
| `Accessible(m, va, size, acc): bool` | Every byte of the access translates successfully |
| `UserOp_<name>(m, args): Machine` | Semantics of each `CALLOTHER` userop, with `requires` |
| `CodeIntact(m): bool` | Code pages mapped as expected and not writable |
| ABI helpers | `ReturnsTo`, `CalleeSaved`, `StackBalanced`, etc. |

Initial modelling assumptions, each a deliberate simplification:
- **No TLB.** Translation always reflects the current page tables. `invlpg` and TLB flushes are no-ops.
- **Faults are proof obligations.** No exception delivery is modelled; every access must be shown not to fault.
- **Single core, no interrupts.**

Each of these can be refined later inside the platform model without changing the translator.

`Translate` and the page-walk internals are opaque outside the platform's own lemma files.

### 8.4 Shared lemma library (`lemmas/*.dfy`)

Named semantic lemmas, written once and reused across programs, for example:
- A store outside the page-table pages preserves `Translate` for all addresses.
- A store to a writable data page preserves `CodeIntact`.
- Mapping a page with given flags makes `Accessible` true for that range.

This library is where proof effort is meant to accumulate.

## 9. Spec files (`.pcvs`)

Spec files attach Dafny expressions to binary locations. Within expressions, `m` is the current machine state and `m0` is the state at function entry.

```
function read_inc @ 0x401000
  requires Accessible(m0, m0.RDI, 8, Read)
  ensures  m.RAX == VLoad64(m0, m0.RDI) + 1
  ensures  CalleeSaved(m0, m) && ReturnsTo(m0, m)
  writes   {}                                  // memory frame: no stores

function memcpy @ 0x402000
  requires Disjoint(m0.RDI, m0.RSI, m0.RDX)
  requires AccessibleRange(m0, m0.RSI, m0.RDX, Read)
  requires AccessibleRange(m0, m0.RDI, m0.RDX, Write)
  ensures  BytesEq(m, m0.RDI, m0, m0.RSI, m0.RDX)
  writes   [m0.RDI, m0.RDI + m0.RDX)

loop memcpy+0x10
  invariant m.RCX <= m0.RDX
  invariant BytesEq(m, m0.RDI, m0, m0.RSI, m0.RDX - m.RCX)
  decreases m.RCX

jump dispatch+0x2c targets { dispatch+0x40, dispatch+0x58, dispatch+0x70 }

call handler+0x18 targets { on_read, on_write }

hint memcpy+0x24
  StoreOutsidePageTablesPreservesTranslate(m, m.RDI);

function idle_loop @ 0x403000 nonterminating
```

Rules:
- **Locations** are `symbol+offset` where Ghidra has a symbol, otherwise an absolute address. Symbol-relative keys survive small binary changes.
- **`writes`** is a memory frame. The translator turns it into an `ensures` clause stating that memory outside the listed ranges is unchanged.
- **`hint`** inserts Dafny lemma calls or `assert`s at an address. Hints are budgeted (section 11).
- **Orphans.** The translator reports every spec entry whose location no longer exists or no longer matches a loop head, jump or call. Orphans are errors, never silently dropped.

## 10. Proof obligations

For each function, Dafny checks:

1. Postconditions, including memory frames and `CodeIntact`.
2. Loop invariants: established on entry and preserved by each iteration.
3. Termination of loops, unless the function is marked `nonterminating`.
4. No faults: `Accessible` holds at every load and store.
5. Every executed `CALLOTHER` has a model whose `requires` holds, or is unreachable.
6. Every indirect jump or call target lies in its declared set.
7. Every callee's `requires` holds at each call site.

## 11. Performance and maintainability rules

These are enforced by tooling where possible.

1. **Opaque by default.** `Mem` internals, `Translate`, the page walk and expensive arithmetic are opaque. Only library lemma files may `reveal` them. The translator rejects `reveal` in hints.
2. **Bit vectors only.** Generated code and library specs avoid `int` conversions unless a spec genuinely needs unbounded arithmetic.
3. **Split large verification conditions.** Functions above a size threshold are emitted with `{:isolate_assertions}`, or split into per-region methods.
4. **Hint budget.** Each function has a configurable maximum number of hint statements (default: 5). Exceeding it is a warning in development and an error in CI. The intended fix is a library lemma or a stronger invariant, not more hints.
5. **Resource limits in CI.** All verification runs use a fixed `--resource-limit`. `dafny measure-complexity` is run periodically to flag proofs close to the limit.
6. **Specs are the review surface.** Code review focuses on `.pcvs` files, the platform model and library lemma statements. Proof bodies are checked by Dafny and get lighter review.

## 12. Tooling

```
pcv export   <binary> -o export.json          # runs the Ghidra headless script
pcv lift     export.json --specs specs/ -o gen/
pcv verify   [--function NAME] [--jobs N]
pcv orphans                                    # stale spec entries
pcv stats                                      # hint counts, resource usage per function
```

Diagnostics are mapped back through `srcmap.json`, for example:

```
read_inc+0x0 (0x401000) MOV RAX, qword ptr [RDI]
  error: precondition for VLoad64 might not hold
  related: Accessible(m, m.RDI, 8, Read)
```

Users should never need to open generated Dafny to understand an error, though they can.

## 13. Milestones

| # | Milestone | Exit criterion |
|---|---|---|
| M0 | Spike | 2 or 3 functions that are painful in the current Lean framework (one loop, one paging-related) hand-written in the target Dafny shape. Verification time and annotation size measured and judged clearly better. Stop if not. |
| M1 | Exporter + straight-line translation | Loop-free functions with contracts verify end to end; flag liveness implemented. |
| M2 | Memory library, identity `Translate` | Memory lemmas proven; functions with loads and stores verify under a flat mapping. |
| M3 | Control flow and calls | Reducible loops, irreducible fallback, `BRANCHIND`/`CALLIND` specs, modular calls, orphan reporting. |
| M4 | Paging | Real page walk in the platform model; `CodeIntact`; page-table framing lemmas; a real privileged routine verified. |
| M5 | Refinements (as needed) | Exception delivery, TLB modelling, interrupts. |

## 14. Open questions

1. First target ISA and platform (determines the first platform model and register set).
2. Memory granularity: should `Mem` expose 64-bit words as the primary view, with bytes derived, or the reverse? Decide using M0 measurements.
3. Whether common instruction idioms (`REP MOVS`, `REP STOS`, `CPUID`-style userops) get built-in library summaries or are left to platform files.
4. Ghost state in specs: whether `.pcvs` needs ghost variables beyond `m` and `m0` (for example, logical counters in invariants).
5. Whether to cache verification results per function, keyed by a hash of generated code, specs and library versions.

## 15. Risks

| Risk | Mitigation |
|---|---|
| SMT performance on large states | Opaque memory, flag liveness, VC splitting, M0 spike before committing |
| Proof brittleness across Dafny/Z3 versions | Resource limits, `measure-complexity`, pinned tool versions |
| Hint accumulation recreating unreadable proofs | Hint budget, lemma library, review of hint counts |
| Platform model errors | Small, readable model; reviewed as carefully as specs |
| SLEIGH errors | Accepted risk; checked outside this tool |
| CFG structuring bugs in the translator | Translator checks the CFG against branch ops; generated code stays readable |
