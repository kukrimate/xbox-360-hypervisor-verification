# Monitor invariants of the paging and DVD locks: design (PROPOSED 2026-12-06, not yet agreed)

The image-loader handlers (0x11-0x1a, 0x1c-0x1e) and the encrypted-allocation handlers (0x49-0x4d)
store PTEs and region descriptors under the paging lock 0x6920 (r2 + 0x1_6920). Their memory
safety rests on facts about the PTE table and the descriptors that hold whenever the lock is free
(SPEC §4.3-4.5). This note proposes how to state and use them in the Dafny proofs. Sources: SPEC
§4, FINDINGS D1-D4, D10, D11, and a survey of the 18 handlers (2026-12-06, every claim with its
instruction address; summarised below; its finding on 0x4d confirmed, FINDINGS D10).

## 1. What the handlers need
Every handler takes 0x6920 before its first PTE or descriptor access and releases it on every
path (survey: acquire/release addresses per handler). What they rely on at the acquire:

| Fact | Statement | Used by |
|---|---|---|
| J′ | every PTE, valid or not: sel ∈ {0, 3}, or sel = 1 with (w, page) ∈ K | 0x13 (sets valid without looking), 0x15, 0x17, 0x19 (write through an unchecked translation) |
| JP | page(PTE) < 0x2000 (the PPT index) | 0x14, 0x1d, 0x1e, 0x4a, 0x4c, 0x4d (PPT stores); broken by D2 |
| JW (+ JZ′, JH) | a chain open at the last cell ends there | the unbounded walks of 0x16, 0x1c, 0x1d, `0x2b0a0` (0x4a-0x4c) |
| JD, JA, JA′ given state ∈ 1..4 | D.lo, D.hi in the table; the NIB range of D fits | 0x13, 0x14, 0x15, 0x1a |
| JC on window chains | a chain starting in [0x8c00_0000, 0x8e00_0000) has page(first) + length ≤ 0x2000 | 0x4c (`0x2b590`) |
| JT | the import-shim count ≤ 0x3f (already in the proofs) | 0x17 |

Changes to SPEC §4 this implies:
- J′ replaces J for the PTE table: J (only valid cells) is too weak, since 0x13 makes cells valid
  whatever their selector. Every writer stores sel 0 or 3 (survey: `0x2d024`, `0x2b29c`, `0x2a348`,
  `0x2b394`), so J′ should hold; J follows from it.
- JD and JA become conditional on the descriptor's state ∈ {1, 2, 3, 4}: 0x11 and 0x16 store
  D.lo, D.hi and D+0x14 before checking them and leave them on the failure paths, which set state
  0 (or 0xf); every reader requires state ∈ 1..4. Plus JA′ (0x15's NIB clear is bounded by the
  cell count, not by the size): D+0x35 & 1 ⇒ (D+0x36 >> 1) + 8·((D.hi − D.lo)/4 + 1) ≤ 0x8000.
- JC restricted to chains that start in the allocation window (as stated it is broken by ordinary
  image loads, which make sel-3 cells with flag 0x2 and unrelated pages: survey finding 2, to
  confirm), or replaced by the bound 0x4c needs directly.

## 2. Encoding
- `PagingInv(m)`: an opaque predicate, the conjunction of J′, JP, JZ′, JH, JW, the conditional JD,
  JA, JA′ and the window JC, over the cells RA [0x168_01f5_0000, +0x8000) and the two descriptors
  (r2 + 0x1_6680 + 0x38·i). It mentions no stack memory.
- The rely: while no thread holds 0x6920, `PagingInv` holds (a monitor invariant, with mutual
  exclusion, which the lock-ownership rely already assumes, PROOF.md Locks). The PTE table is
  already rely-only for 0x6920 (§5.5), and the descriptors' fields become cells of 0x6920.
- At the acquire of 0x6920 (a `Lock` call with r3 = r2 + 0x1_6920): pcvr adds the fact
  `PagingInv(mem)`. At its release: pcvr checks `PagingInv(mem)`. Sound for the stack
  abstraction because `PagingInv` reads only cells outside every stack (the slot abstraction
  changes only stack memory, doc/pcvr-design.md, Call row).
- Facts about owned cells across environment steps. The generated code calls `Env` after every
  instruction; its `Rely` (opaque) keeps the cells of the locks this thread holds, but nothing
  carries a fact about those cells from one instruction to a later one. `PagingInv` while 0x6920
  is held needs this, and so does the DVD state (0x2b's `0x27778`: the count at D + 0x151 below
  D + 0x23, compared before its loop and reloaded by `0x25210`, bounds the swap's stores; found
  2026-12-06). Proposal: a routine directive `holds P LEMMA_ENV LEMMA_STORE` over an opaque
  predicate P of memory; pcvr adds `LEMMA_ENV` after each `Env` and `LEMMA_STORE` after each store
  while P is asserted, both lemmas proved once (P reads only owned cells, so `Rely` keeps it; a
  store keeps it if it misses P's cells or re-establishes it, the latter by hint).
- The same two mechanisms, per lock, serve the DVD lock 0x6e50: `DvdInv(m)` over the DVD state
  D = r2 + 0x1_6ba0. Found 2026-12-06: 0x2e's mode-1 check `0x25530` hashes (`0x22db8`) three
  ranges, the third of length (0x7f4 − idx) · 16 with idx = D + 0x25c & 0x7ff; for idx > 0x7f4
  it wraps to nearly 2^32 and the SHA-1 update `0x22bd0` overruns its context (A11's caveat,
  Digest2). 0x25298, which alone sets mode 1 (D + 0x148), clamps idx to ≤ 0x7f4 (`0x25360`-
  `0x25384`); so DvdInv: D + 0x148 = 1 ⇒ D + 0x25c & 0x7ff ≤ 0x7f4 (others as the remaining DVD
  handlers need them: 0x2a, 0x2c). Every DVD handler that writes D + 0x148 or D + 0x25c would be
  checked against it at its release.
- Value-checked stores (`StoreV`, §10) stay for J at every store: J′ ⇒ J, so the refill handlers,
  which read without the lock, are unaffected.
- Handlers break and restore `PagingInv` inside their loops; each loop states what holds of the
  cells done so far. The quantified chain predicates are kept away from the handlers' queries by
  lemmas, one per kind of update, proved once in `platform/`:
  - writing a cell that is not open and keeps flags 0x10/0x20 clear;
  - zeroing a whole chain, first to last (0x1d), or cells following a last cell (0x15);
  - creating a chain over zero cells (0x11, 0x49);
  - changing only the low nibble, selector, whitening or page of a cell (0x13, 0x14, 0x1c, 0x4a,
    0x4b), which leaves first/last flags as they are.
  The chain walks get the invariant "from a first cell, every cell so far is open and not last",
  and JW bounds them.

## 3. Expected outcome
Under the oversight policy, the invariants are kept and the handlers that break them are findings:
- 0x49 breaks JH and JP (D2, D4); 0x4d breaks JZ′ and JW inside its range, after which the walks
  of 0x1c and 0x1d can leave the table (FINDINGS D10, confirmed 2026-12-06), and zeroes PTE[0xe00];
- D2's page bound also reaches the PPT stores `0x2a048`, `0x2af28`, `0x2b6a0` and `0x29ca8`.
Their specs are expected to FAIL exactly at those stores (tests/expected.txt), the others to
verify. 0x14's hashed copy goes through the window 0x7a (`0x33d8`, r5 = 0x3d), which becomes an
owned window of 0x6920 (SPEC §5.5).

## 4. Order of work
1. Confirm the survey's finding on JC (ordinary image loads) by reading the code.
2. `PagingInv` and its update lemmas in `platform/Hv.dfy`, proved in tests/Platform.dfy.
3. pcvr: the acquire fact and the release check for 0x6920, and the `holds` directive (§2);
   first used on `0x27778` (pending/dvdnext.pcvs).
4. The handlers, simplest first: 0x12, 0x18, 0x1d, 0x1e, 0x1c, 0x13, 0x1a, 0x15, 0x16, 0x14,
   0x11, 0x17, 0x19; then 0x49-0x4d.

5. DVD: `DvdInv`, then 0x2b (pending/dvdnext.pcvs), 0x2e, 0x2a, 0x2c.

## Open questions for the user
- J′ instead of J for the PTE table, and JD/JA conditional on the state: agreed?
- JC: restrict it to the allocation window, or state only the bound 0x4c needs?
