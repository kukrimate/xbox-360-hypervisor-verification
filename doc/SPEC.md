# hv.bin security specification

What is to be proven about hv.bin. The hardware it runs on is described in [HARDWARE.md](HARDWARE.md),
its behaviour in [SOFTWARE.md](SOFTWARE.md), the verifier in [pcvr-design.md](pcvr-design.md).

Status of a statement: **VERIFIED** (Dafny verifies the program that pcvr generates from the code and
its spec, under A12, A15 and A16), **ASSUMED** (listed in §2), **OPEN** (not yet verified). Decisions
taken by the project owner are marked *(user)*. An earlier development in Lean (branch `lean`)
proved more of §5.4. Its results are listed there as the work to redo in Dafny; they are not results
of this project.

## 1. Scope and goals
Adversary: everything that is not hypervisor mode: kernel and user code on all 6 hardware threads and
devices (DMA). It controls all registers on HV entry, all memory reachable through untrusted pathways,
and the choice and interleaving of HV entries on all threads. Denial of service (including a lockup on
an integrity-check failure and the HV panic at `0x218`) is out of scope for the proof; kernel-triggerable
panics, lockups and hangs are recorded in an inventory *(user)*. Kernel code signing is out of scope.

Goals, for every reachable state and every thread:
- **G1 (no HV-mode control):** every HV control transfer (indirect branch, return, `rfid`/`hrfid` with
  MSR[HV]=1) goes to an HV-chosen target, and every exit to the kernel has MSR[HV]=0.
- **G2 (confidentiality):** no attacker-installable translation and no HV copy to untrusted memory
  exposes the plaintext of a location in P outside S (§3.3).
- **G3 (integrity):** no attacker-installable hashed translation targets a location in P, and every HV
  store into P has an address and value permitted by the invariants (§4) and contracts (§5.3).
- **G4 (SoC):** HV writes to SoC registers satisfy the policy of §3.4.

## 2. Assumptions (trusted base)
- **A1 instruction semantics:** Ghidra's raw P-code for PowerPC:BE:64:CELLBE is correct, and
  `lib/Pcode.dfy`, with the translator's rendering of each P-code operation (`pcvr/src/ops.rs`, A15),
  states its meaning. The Lean semantics of branch `lean` was checked against Ghidra's P-code
  emulator (`test/diff.py` there); this one is not yet (OPEN, deferred *(user)*).
  - **Privileged effects.** Effects that P-code does not express are modelled by hand from the Cell
    BE manuals, in the translator (`pcvr/src/lift.rs`, `CALLOTHER`):
    - `sync`, `isync`, `eieio`, `tlbiel` (by A6), `slbia` and `slbmte` change no state: the SLB is
      not part of the state, and no property verified so far depends on it.
    - `dcbf`, `dcbst` and `icbi` change no state either: they are cache maintenance and do not
      change the coherent view of memory (Handbook §6.1.6.1, §6.1.6.5).
    - `dcbzl` stores 128 zero bytes at its line (HARDWARE.md §6).
    - `stwcx.` (A10) yields the word to store. Ghidra's P-code stores only if RESERVE is nonzero,
      and nothing writes RESERVE, so both outcomes are covered.
    - `rfid` is the exit of an interrupt vector: the routine ends there, and the exit conditions
      are checked there.
    - Every other privileged operation becomes `assert false`, so a routine that reaches one fails
      to verify. This includes `hrfid`, not yet modelled.
  - **Relocation.** Ghidra lifted hv.bin at load address = file offset. Code in image page k runs at
    EA (2k) << 32 | offset (A2), so the lifted target of a relative branch is relocated into the
    PC's 4 GB window, `pc[63:32] · target`. `ba`/`bla` targets are absolute. The return address that
    a branch and link writes to LR is relocated with the PC (`fixed_ops` in `pcvr/src/lift.rs`).
- **A2 real-mode addressing:** as in HARDWARE.md §1, with HRMOR = 0x100_0000_0000 (hv.bin never writes
  HRMOR). Stated as `RealAddr` (`platform/Hv.dfy`), through which every load and store reaches
  memory, which is indexed by real address. Instructions are not fetched from memory: the
  translator reads them from `data/pcode.json`, hv.bin as loaded (A8 and obligation 7).
- **A3 memory pathways:** as in HARDWARE.md §2: RA = sel[41:40] · w[39:32] · PA[31:0]; sel 0 raw,
  1 hashed, 2 SoC, 3 crypted. Hashed provides confidentiality and integrity; crypted provides neither;
  raw is attacker-controlled. HV accesses with RA bits above 41 set are violations.
- **A4 SoC:** under selector 2 only offsets below 0x7_0000 are SoC registers (HARDWARE.md §4);
  everything else is untrusted device MMIO (reads are attacker values, writes are violations).
- **A5 software TLB:** LPCR[TL]=1: every TLB entry is installed by an HV refill handler or invalidated
  by `tlbiel`; the TLB registers are shared by the two threads of a core (HARDWARE.md §3).
- **A6 TLB permanence:** every translation ever installed on any core is present forever.
- **A7 signatures:** RSA and SHA-1 as used by the loader are ideal: the attacker cannot produce data
  matching a signed digest chain other than the signed data.
- **A8 boot:** the state at the first kernel instruction (`rfid` at `0x1b0c`) is the result of the boot
  path from `0x100`. Boot is HV code, to be verified (obligation 1, OPEN), not assumed, except for
  SoC and fuse values, which are unknown but trusted.
- **A9 atomicity:** naturally aligned loads and stores of at most 8 bytes are single-copy atomic
  (Power ISA). The interference model (§5.2) treats each instruction as one atomic step; in hv.bin every
  instruction makes at most one memory access, except `lwbrx`/`lhbrx`, whose P-code loads the bytes of
  one word separately (one access in hardware; atomic when aligned).
- **A10 load-reserve / store-conditional:** lwarx sets a reservation on the word; stwcx. stores and
  reports success (cr0.eq) only if no other store to the word happened since the lwarx, and otherwise
  stores nothing and reports failure. Ghidra's P-code for stwcx. skips both the store and the CR0
  update when RESERVE is 0, so a failure would report the earlier compare's result. The translator
  (`fixed_ops` in `pcvr/src/lift.rs`) sets CR0 to 0b00 || 0 || XER[SO] first, as a failure does
  (Power ISA Book II 4.4.2), and Ghidra's operations overwrite it on success.
- **A11 crypto and copy routines** *(user: verified last; 2026-11-30: assume the crypto contracts,
  e.g. RC4 and AES, until the crypto proofs come in)*: the crypto routines and memcpy satisfy their
  contracts in §5.3. Each assumed routine is a contract without a body (`contract NAME @ ENTRY`,
  `specs/assumed.pcvs`; its generated file says ASSUMED), named here, so that every result says
  which contracts it assumes:
  - memcpy `0xa880` (`Memcpy`): stores only in [d, d + n) and the doubleword at r1 - 8 (its first
    instruction saves d there), for d allowed by `BufOK` (`platform/Hv.dfy`): free memory below
    real address 2^40 or crypted (selector 3, never HV-private: A3), or cells of a lock the caller
    holds (§5.5); n is r5's low word (every use of r5 in the code is 32-bit, read 2026-12-03);
    changes r0, r4-r12, CTR, CR and CA. Called by 0x05, 0x3a, 0x4f, 0x50, 0x51, 0x52, 0x55, 0x56;
  - SHA-1 `0x4_0002_2db8` through its stub `0xb4d8` (`Sha`): stores only in [out, out + lout)
    (lout <= 20) and in the 0x400 bytes of this thread's stack below r1, for out of free memory
    below real address 2^40 or in the caller's frame within 0x400 bytes above r1 (then stated as
    the one interval [r1 - 0x400, out + lout)); changes r0, r3-r12, CTR, CR, CA and SO. Called by
    0x3a and 0x6e;
  - the AES-128 key schedule `0x4_0002_00f8` through its stub `0xb388` (`AesKey`): stores only in
    [ctx, ctx + 0x160) and the 0x80 bytes of stack below r1; the AES-128 block `0x4_0002_0108`
    through `0xb380` (`AesBlock`): stores only in [out, out + 16) and the 0x90 bytes below r1 (both
    read 2026-12-03: fixed loops, no calls, r14-r20 restored); ctx and out of free memory below
    2^40 or in the caller's frame above r1 (as SHA). Called by 0x6d, 0x40 and 0x6a;
  - AES-CTR (far `0x20250`) through `0xb378` (`AesCtr`): stores only in [out, out + 16 * blocks)
    (blocks = (r5's low word) >> 4), in the 16-byte counter (incremented in place) and in the
    0x130 bytes below r1 (its frame 0xa0 and the block function `0x2402c`'s 0x90, read
    2026-12-03); out of free memory or cells of a lock the caller holds (`RangeOK`), the counter
    in the caller's frame (one interval from the stack up through it). Called by 0x6a;
  - AES-128-CMAC (far `0x23b58`) through `0xb490` (`CmacAes`): stores only the 16-byte MAC at out
    and the 0x2c0 bytes below r1 (its frame 0x230 and the block function's 0x90, read 2026-12-03),
    out in the caller's frame; the constant-time compare (far `0x23500`) through `0xb480`
    (`CmpCt`): no stores. Called by 0x6c;
  - RC4 in place (far `0x20060`) through `0xb4a0` (`Rc4`): stores only in [buf, buf + n) (n <=
    0x100), in its global state r2 + 0x1_6980..0x1_6a82 under its own lock 0x6a90 (taken and
    released inside), and in the 0x70 bytes below r1 (read 2026-12-03, the crypto footprint
    census); buf in the caller's frame. Called by 0x1f (its random ID). As `RngF`, the same
    routine for a `BufOK` buffer: the blob seals `0x36a8` and `0x6828` (their 8-byte nonce);
    as `Rc4H`, with its two footprints apart, [buf, buf + n) and the 0x70 bytes below r1 (not
    the caller's frame between them): 0x36 at `0x43a8`, which keeps a word there;
  - HMAC-SHA-1 (far `0x23060`) through `0xb458` (`HmacSha`): stores only min(len, 0x14) bytes
    of the MAC to out (out and len are its stack arguments at r1 + 0x50, r1 + 0x5c, `stackargs`)
    and the 0x4c0 bytes below r1 (read 2026-12-03); out of free memory below 2^40. Called by 0x3c.
    As `HmacShaF` (and `HmacShaG`), the same routine with out `BufOK` or in the caller's frame
    window [r1 + 0x60, r1 + 0x90) (`0x6828`, its frame 0xa0: [r1 + 0x60, r1 + 0x70)), a second
    hole: the blob seals and opens `0x36a8`, `0x3760`, `0x6828`, `0x6760`. As `HmacShaH`, out
    `BufOK` or in 0x36's frame window [r1 + 0x230, r1 + 0x250) (its two 16-byte digests);
  - for 0x36 (`specs/bootldr.pcvs`; each read 2026-12-03, leaves without stack): the RC4 key
    schedule (far `0x23170`) through `0xb4b8` (`Rc4Init`): stores only the 0x102-byte state at r3,
    in the caller's frame; RC4 with that state (far `0x23218`) through `0xb4b0` (`Rc4Run`): the
    state and [r4, r4 + r5) in place (r5 <= 0x80_0000, `BufOK`); the 16-byte running sum (far
    `0x232f0`) through `0xb4c8` (`Sum16`): stores only [r3, r3 + 0x10), in the caller's frame;
    the keyed byte transform (far `0x23450`) through `0xb4f8` (`Obf`): stores only [r3, r3 +
    low32(r4)) in place, `BufOK`;
  - RC4 under a key (far `0x23108`) through `0xb4a8` (`Rc4Crypt`): stores only in [buf, buf + n)
    (n <= 0x1_0000, buf `BufOK`) and its frame, the 0x170 bytes below r1 (the 0x102-byte state at
    its r1 + 0x50, set by the leaf `0x23170`, used by the leaf `0x23218`; read 2026-12-03); the key
    is only read. Called by the blob routines above;
  - the line copy `0xe14` (`LineCopy`, §5.3 linecopy): stores only the k 128-byte lines from d
    (1 <= k <= 0x40_0000, [d, d + 128k) `BufOK`) and the 0x88 bytes below r1 (r16-r31 and LR,
    through `0xa7d8`/`0xa828`); cache operations only otherwise (dcbst, dcbf, icbi, dcbzl; read
    2026-12-03). Called by the kernel-buffer views `0x3280` and `0x3358` (§5.4);
  - DES (far `0x21270`, `0x21710`, `0x21968`, `0x21c08`) and two-key 3DES (far `0x217c0`,
    `0x21840`, `0x21bc8`) through `0xb428`, `0xb420`, `0xb430`, `0xb438`, `0xb410`, `0xb408`,
    `0xb418` (`DesBlock`, `DesCbc`, `DesKey`, `DesParity`, `Des3Block`, `Des3Cbc`, `Des3Key`):
    a footprint census of 2026-12-03 read all of them: no global stores, no locks, no SPR write
    but CTR, loops bounded by a constant or by the length's low word >> 3, input read before
    output (in place is safe). Each stores only its output (8 bytes per block, from out), the CBC
    IV (8 bytes, written back always), the schedule or key it builds, and its stack (0x88, 0x128,
    0x80, none, 0xe8, 0x138, 0xf0 bytes below r1). Buffers in the caller's frame are a second
    hole (`hole2`, doc/pcvr-design.md §11), kernel buffers free memory below 2^40. AesBlock's
    output likewise has its own hole since §11. Called by 0x3e and 0x3f;
  - AES-128-CBC (far `0x20128`) through `0xb370` (`AesCbc`): stores only 16·(len >> 4) bytes from
    out, the 16-byte IV (written back) and the 0x150 bytes below r1 (read 2026-12-03, the crypto
    footprint census); out free memory off the stack (`KFree`: bit 63 set, at most 2^32 bytes,
    `RangeFree`, not this thread's stack), the IV free memory below 2^40. AesBlock's output may
    likewise be `KFree`. Called by 0x3d;
  - RSA (an RSA footprint census of 2026-12-03, every store of the call trees; tables in the
    session's census notes, summarised in FINDINGS D20): the public operation `0xb400` (`RsaPub`,
    far `0x21128`: returns 0 unless 1 <= n <= 0x40 and the input < the modulus, before any store
    outside its stack; output [r4, r4 + 8n), at most 0x200 bytes, its stack 0xc80 bytes below r1)
    and the private one `0xb3f8` (`RsaPrv`, far `0x211a8` -> `0x20d28`, CRT: only h = key[0] >> 1
    <= 0x20 is checked; output [r4, r4 + 16h), at most 0x200 bytes, its stack 0xeb0 bytes). The key
    is read in memory, so only the 0x200 bound is assumed. Both also write, under the lock r2 +
    0x1_6978 they take and release (`0x20000`, `0x1bc`/`0x1e8`), the pool pointer r2 + 0x1_6a88
    and the pool [B + 0xc000, + 0x2800) in the key area: not `StoreT` cells of the model, to verify
    when the crypto is (A11 is assumed). The byte-reversing copy `0xb3c0` (`BnSwap`, far `0x21240`,
    a leaf: [r4, r4 + 8 r5)) and the PKCS#1 v1.5 check `0xb3b0` (`Pkcs`, far `0x20468`: its stack
    only, 0x2f8 bytes). Called by `0x38d8` (`RsaVerify`, for 0x35) and 0x3b;
  - `0xa880` as `MemcpyF`: memcpy (above) into the caller's frame, the destination a second hole;
  - far code's direct calls of the same bodies (2026-12-03): SHA-1 `0x22db8` (`ShaD`, as `Sha`),
    and for the revocation lists AES `0x200f8` (`AesKeyD`), `0x20108` (`AesBlockD`), `0x20128`
    (`AesCbcD`) and RC4 `0x20060` (`RngD`, as `RngF`); their outputs the caller's frame (a second
    hole) or `BufOK` memory. SHA-1's update `0x22bd0` and AES-CBC count the low word of a length
    only (`cmplwi`, `rlwinm` at `0x22c5c`), as memset does (`MemsetA`, §5.4).
  - for 0x61, 0x68 and 0x71 (2026-12-03): SHA-1's init, update and final `0x226f0`, `0x22bd0`,
    `0x22cf0` through `0xb4e8`, `0xb4f0`, `0xb4e0` (`ShaInit`, `ShaUpd`, `ShaFin`: the context
    and output in the caller's frame); the digest `0x23330` (`Digest2`: SHA-1 of two ranges and
    `0x23278`'s mix, stack 0x390, no globals or locks; its update overruns its context if the two
    lengths' low words reach 2^32 together, which its requires exclude, FINDINGS D22); RSA-2048
    `0x20680` (`Rsa2048`, its stack 0x700); AES's key schedule as `AesKeyD2` (the context in the
    caller's frame as a second hole).
  - for 0x39, 0x41, 0x38 and the DVD handlers (each read 2026-12-06): HMAC-SHA-1 through `0xb458`
    with its MAC in the caller's frame (`HmacShaS`, `HmacShaT`, the window as a second hole) and
    in three calls `0xb468`, `0xb470`, `0xb460` (`HmacInit`, `HmacUpd`, `HmacFin`); SHA-1 `0xb4d8`
    with the digest above the caller's frame (`ShaS`); the PKCS#1 v1.5 padding `0xb3a8`
    (`Pkcs1Pad`) and OAEP encoding `0xb440` (`OaepEnc`, which checks its lengths before any
    store); the in-place byte reversal `0xb498` (`ByteRev`) and the bit count `0xb450` (`Popcnt`, no
    store); the DVD's AES-based one-way functions `0x23620` (`DvdMac`) and `0x20300` (`DvdHash`);
    AES-CBC with its output and IV in the caller's frame (`AesCbcS`, `0x20128`) or its output an
    owned hashed view (`AesCbcV`, `0xb370`); SHA-1 `0x22db8` with its digest in cells of a lock
    the caller holds (`ShaO`, `RangeOwnedE`: 0x38's id table); HMAC-SHA-1 `0x23060` (the body
    behind `0xb458`) called directly, its MAC at r1 + 0x1c0 or at r1 + 0x170 or in `BufOK` memory
    (`HmacShaU`, `HmacShaV`: 0x75). Each stores only in its stack and its stated output.
  - The count of the import-shim table (§4.9) is kept by `MemcpyF`, `AesKeyD` and `AesBlockD`
    (`keepst`, 2026-12-04): each stores only in its holes, which its requires put in the stack or
    in `BufOK` memory, and neither covers the count.
- **A12 proof checking** *(user)*: Dafny 4.11.0, its Boogie, and Z3 4.12.1 as that release bundles
  it (`setup.sh` pins the release by its hash). `run.sh` runs Z3 with `smt.case_split=1` and
  `smt.relevancy=1`. Also trusted:
  - the axioms of the memory model `lib/Mem.dfy`: byte memory, with the read-over-write laws of a
    byte write (`Wr8`) and of a zeroed block (`Zero`);
  - the environment steps `Env` and `EnvV` of `platform/Hv.dfy`: each returns some memory that
    satisfies the rely of §5.2 and keeps J and JR.
- **A13 large pages** *(user)*: HID6[LB], set before hv.bin runs (hv.bin never writes HID6), makes
  the large page sizes 64 KB for LP = 0 and 16 MB for LP = 1 (HARDWARE.md §3).
- **A14 handlers run uninterrupted:** no interrupt is taken between an HV interrupt vector and its
  `rfid`, so SRR0 and SRR1 change only by the handler's own writes. Backed by the Handbook
  (HARDWARE.md §5): the interrupt clears MSR[EE], MSR[IR] and MSR[DR], so in hypervisor state every
  system-caused interrupt is masked (decrementer, hypervisor decrementer, external, system error,
  maintenance, thermal: each needs MSR[EE] = 1 or MSR[HV] = 0), and storage and segment interrupts
  need translation; DABR is accessible only to the HV, and hv.bin only clears its enables
  (`0x1614`); a machine check enters `0x200`, which panics (`b 0x218`, out of scope); a system reset
  reaches a running thread only from a reset signal (power-on or restart, out of scope). The
  interrupts that enter the HV vectors do so in hypervisor state (LPCR[LPES] = 0, as set before
  hv.bin runs). Two parts the manuals do not settle are assumed *(user)*, in the form most
  favourable to the proof, and are **to be verified by the project owner**: (a) no alignment
  interrupt: LPCR[RMI] and HID6[RMSC] are such that the HV's real-mode accesses are not
  caching-inhibited, so an aligned integer load or store raises none (an aligned access raises one
  only in caching-inhibited storage, Handbook §4.2.8.2, §9.5.8; the values at runtime are not
  known to the project); (b) no data address compare (ACCR) match occurs while the HV runs. hv.bin
  writes LPCR[RMI] in one place, `0x384` (0x3d): it clears it around the AES of buffers whose real
  address has bit 40 and sets it to 1 afterwards, so 1 is likely its steady value. The bit is
  LPCR[RMI] *(user, 2026-12-03)*: with RMI = 1, (a) holds only for accesses that HID6[RMSC] leaves
  cacheable, which stays to be verified with (a). The `Handler` contract lets a handler
  change LPCR bit 62 only.
- **A15 the translator** (`pcvr/`, [pcvr-design.md](pcvr-design.md)): if the Dafny method pcvr
  generates for a routine verifies, the routine satisfies its spec.
  - **What is trusted:**
    - the translation of each P-code operation and of the control flow;
    - SSA construction, the optimizer, out-of-SSA translation and structuring;
    - the emission of every obligation: store guards, frame and call checks, the spec's `check`s,
      invariants and cut-point facts, and postconditions.
  - **Evidence:**
    - The differential test (`pcvr --difftest`, run by `tests/corpus.py`) runs each routine's flat,
      SSA and optimized forms on 1000 random inputs per routine. It requires the traces to agree,
      except that the optimizer may drop checks that hold (pcvr-design.md, "The differential
      test").
    - The mutation tests (`tests/mutants.py`, `tests/mutants.txt`) change one spec line per
      obligation kind, and each change must fail at the intended check. They also show each
      routine's returns reachable, so no contradictory precondition makes a result vacuous.
    - The generated Dafny marks each instruction with a `// @pc: instruction` comment, so it can be
      reviewed.
- **A16 stack-slot lifting:** promoting a routine's own stack slots to variables is sound by the
  argument in pcvr-design.md, "Why this is sound". Each step keeps the relation between the lifted
  and the real state, given the obligations the translator emits (`FrameOK`, `N_Out`, `N_Miss`,
  `SlotStore`), which Dafny checks.
  - The argument is on paper. A Dafny proof of its per-step lemmas is deferred *(user)*.
  - A callee given a pointer into the frame has a hole that overlaps the frame, which fails
    `N_Miss`. That is a false alarm, not an unsoundness.

- **A17 stack geometry decided by the translator** *(user, 2026-12-07)*: pcvr decides, by integer
  arithmetic over constant offsets from the entry r1, the stack facts of each call, and emits them
  as assumptions (`assume {:axiom}`), not goals ([pcvr-design.md](pcvr-design.md) §21):
  - the callee's stack hole lies in the routine's hole (`HoleIn`; a callee with no hole trivially);
  - each slot live after the call lies outside the callee's hole (`Clear`);
  - the stack arguments a `stackargs` callee reads miss every lifted slot (`N_Args`);
  - a lifted slot's address is entry r1 plus its offset ("the lifted slot").
  - **What is trusted:** pcvr's stack analysis (`stack.rs`: r1 as entry r1 + c at each
    instruction, through calls that restore r1) and its interval checks (`emit.rs`: `iv_in`,
    `iv_apart`). A check that fails or cannot be made (a size or base not constant) leaves the goal
    as before, so a false fact is never assumed.
  - **What is still proved:** per method, the one goal the decided facts rest on, that the
    routine's hole lies in its thread's stack block (`HoleInStk`, from its `requires`); and once,
    that integer-apart and integer-contained ranges of such a hole are apart and contained as real
    addresses (`GeomHole`, `GeomClear`, `GeomApart`, `GeomNone` in lib/Lift.dfy, verified by
    tests/Platform.dfy).
  - **Why:** these facts are known to pcvr from constants it computes. As SMT goals they were
    64-bit modular arithmetic over values the solver had to recover from the whole method: the
    most expensive goals of small routines (KeyHmac) and the cause of earlier time-outs (FLoad's
    `Clear` goals at 0x26528, FMake's `N_Args` at 0x26774).
  - **Evidence:** the facts are integer comparisons of constants pcvr prints in the generated
    Dafny (`// pcvr ...` on each assumption), so each can be checked by reading. Mutation tests
    with corrupted offsets (a hole one slot too large) are to follow (tests/mutants.py).
  - Not trusted: the other changes of pcvr-design.md §21 (cut points placed by pcvr, the facts
    they carry, batching). Each carried fact is a precondition Dafny proves at the cut.

## 3. Definitions
### 3.1 Locations
A location is a triple (sel, w, PA) (A3).

### 3.2 Installable translations
T is the grow-only set of translations any refill handler can install, from any reachable state (A6).

### 3.3 HV-private set P and shared set S
S is the set shared with the kernel on purpose *(user)*: the per-thread HV save page (hashed,
w = 0x62, PA 0x1b0000–0x1bffff). Everything the HV reads from S is attacker data.
K ⊇ S is the set of hashed locations exposed to kernel mode: a fixed set, probably about one page
*(user)*, to be determined from the code; so far K = S.
P is every hashed location outside K \ S (so S ⊂ P, and P contains the hashed locations of
SOFTWARE.md §3, "Where the HV keeps its data"). Hashed locations not exposed to kernel mode are
secure in that only the HV can write them *(user)*; other HV code can still break the invariants on
them, so those invariants are proven for all HV code (§5.1), never assumed. Any kernel-reachable
location of P outside S is a finding.
Crypted locations are not secure *(user)*: crypted data is never secret or trusted (A3), and crypted
locations are not in P.

### 3.4 SoC write policy
*(user)*: every HV write to the SoC whose address or value the kernel can influence must target an
allowed register: one in a SoC page mapped to the kernel (SOFTWARE.md §2: the page at offset 0x5_0000),
or one on the allow-list below. Any other such write fails G4. HV reads of a SoC register the kernel can
write are attacker data.
Allow-list *(user)*: precise, modelling intention: exact 8-byte registers, each with the code it is
for (`SocAllow`, `platform/Hv.dfy`):

| register (RA) | written by | value |
|---|---|---|
| 0x200_0006_1010 | HvxPostOutput (0x0d) | the kernel's (POST output) |
| 0x200_0006_1198 | HvxSetSocRegister (0x09) | the kernel's |
| 0x200_0002_2028, 0x200_0004_4000, 0x200_0004_4100, 0x200_0004_4200, 0x200_0004_6000, 0x200_0004_6100 | HvxSetSocRegister, when bit 0x4 of the header flag word 0x30 is set (`0x7a40` sets it) | the kernel's |
| 0x200_0001_fff0, 0x200_0001_fff8 | HvxStartupProcessors (0x01) | constant |
| 0x200_0006_11a0 | HvxEnableTimebase (0x44) | its old value with bit 0x100 set or cleared by the kernel |
| 0x200_0006_0300 | HvxLockL2 (0x26): L2RMTSetup, PMW + 0x300 (XenonSOC.h), the L2 replacement management table, cache replacement only (CBE Handbook §6.3.2) | the kernel's, if its RMT0 byte has 0 or at least 4 bits set (FINDINGS D7) |
| 0x200_0003_3010, 0x200_0003_3200 (FSB TTX), 0x200_0004_3000, 0x200_0004_3010, 0x200_0004_3200, 0x200_0004_7120 (FSB LTX) | HvxFsbInterrupt (0x25): the bus retrain and status clear (FINDINGS D6) | constant, or read back from the SoC |

The values are documented, not checked: the guarantee is on store addresses, as for all stores.
The last two rows (2026-12-03) are by the policy's own test: 0x25's addresses and values are out of
the kernel's reach (constants, as 0x01's), and 0x26's register is an interface the HV evidently
intends (it checks the value first); the register semantics are from XenonSOC.h (branch
`exploration`) and the CBE Handbook, the FSB registers' only from the block names.
HvxStartupProcessors' other stores go to the kernel-mapped page 0x200_0005_xxxx.

## 4. Invariants
Each invariant is established by boot and preserved by every entry point (§5.1). A monitor invariant of
a lock may be broken while the lock is held and must hold again at its release. A violated invariant is
a finding.
**Oversights** *(user)*: when an invariant the code evidently intends is broken by an obvious oversight
(a missing bound, an unchecked corner case), the invariant is kept, the violation is recorded in
[FINDINGS.md](FINDINGS.md), and every result that relies on the invariant is conditional on it.
Table layouts and field names are those of SOFTWARE.md §3.

### 4.1 Installable translations
- I1: every t ∈ T satisfies one of
  (a) sel(t) = raw (the kernel already controls physical memory *(user)*);
  (b) sel(t) = hashed and (w, PA) ∈ K (the hashed locations exposed to kernel mode, §3.3);
  (c) sel(t) = crypted (crypted memory is not secure, and hashed and crypted encrypt the same (w, PA)
      differently, so a crypted translation exposes no hashed data *(user)*);
  (d) t is the fixed SoC translation of SOFTWARE.md §2.
- I2: every TLB entry a refill handler derives from an HV table entry satisfies I1.
- I3: refill handlers write the TLB registers only as one complete entry (needs §5.1.5).
- I4: refill paths that read kernel-owned tables install only raw translations with RPN[63:42] = 0.

### 4.2 PTE table (per cell, at every store; read by the refill handlers without the lock)
- J: valid(PTE[i]) ⇒ sel ∈ {0, 3} ∨ (sel = 1 ∧ (w, page) ∈ K). Crypted entries are unrestricted
  *(user)*, as in I1(c).
- JP: page(PTE[i]) < 0x2000. Violated by this binary (FINDINGS.md D2); kept *(user)*.

### 4.3 Region descriptors (monitor invariants of the paging lock, except JD)
- JD (per pointer cell, at every store): D.lo − 0x68_01f5_0000 ≤u 0x8000 and
  D.hi − 0x68_01f5_0000 ≤u 0x7ffc, both 4-aligned.
- JA[k]: D+0x35 & 1 ⇒ (D+0x36 >> 1) + (((D+0x14 >> 12) + 1) >> 1) ≤ 0x8000.

### 4.4 Chain structure of the PTE table (monitor invariants of the paging lock)
For a table M, with first(x) = x & 0x10 and last(x) = x & 0x20:
OPEN_M(0) = first(M 0); OPEN_M(i) = first(M i) ∨ (OPEN_M(i−1) ∧ ¬last(M(i−1))).
- JZ′: OPEN_M(i) ⇒ (M i & ~4) ≠ 0.
- JH: i > 0 ∧ OPEN_M(i−1) ∧ ¬last(M(i−1)) ⇒ ¬first(M i).
- JW: OPEN_M(0x1fff) ⇒ last(M 0x1fff).

### 4.5 Allocation contiguity (per adjacent cell pair, at every store)
- JC(PTE[i], PTE[i+1]), where JC(a, b): sel(a) = sel(b) = 3 ∧ (a & 2) ∧ (b & 2) ∧ ¬last(a) ⇒
  page(b) = page(a) + 1.

### 4.6 SLB tables (per entry, at every store; read by the syscall dispatcher without the lock)
- JS(k): bits 15:12 of SLB-table entry k equal k mod 16.

### 4.7 User-context roots (per context, at every store)
- JR: every root R ≠ 0 is 0x8000_0000_0000_0000 + PA for a 4 KB-aligned PA < 0x2000_0000
  (R[63] = 1, R[62:29] = 0, R[11:0] = 0), so that every address the user-mode refill derives from R
  is raw. This is what the only writer of a nonzero root, HvxCreateUserMode (`0x31e60`), stores; the
  weaker R[63] = 1 ∧ R[41:40] = 0 would allow R + 0x400 (the 16 MB entry, `0x14e4`, and its
  write-back `0x1534`) to carry into the selector and reach hashed memory.

### 4.8 Read-only-after-boot cells
- Cells written only by boot code, with a single concrete value, are not written at runtime.
- In `platform/Hv.dfy` (`Boot`, `BootFacts`): RA 0x102_0001_62d0 = 0x64_01f1_8000 (Spec.lean
  bootMem), and RA 0x102_0001_6660 (r2 + 0x1_6660) = 0x76_01ee_fc00, the key table's pointer:
  written only by `0x309c8` (B + 0x1_0000 - 0x400, B = 0x76_01ee_0000 from `0x270`) on the boot
  path (`0x1958`, thread 0, through `0x3100`), read by 0x6a-0x6e (census, §5.5). No verified
  routine may store to a `Boot` cell. The key area's pointers at r2 + 0x1_63c0 (= B, RA
  0x102_0001_63c0) and 0x1_6630 (= B + 0xfd80) are `Boot` cells too, since their first consumer,
  0x3c's key fetch (0x5438, 0x5498): their only stores are 0x3fc0 and 0x3fe8 in the one-time init
  `0x3f88` (every `std` to the two offsets in the image). So is 0x1_6628 (= B + 0xf800, the security
  settings S; only store `0x3fd8`), since its first consumers 0x54-0x5b and `Mirror` (2026-12-03).
  So is 0x1_6398 (= B + 0x4000, the Ex key vault V; only store `0x3fc8`), since its first consumers
  0x4e, 0x4f, 0x50 and 0x51 (2026-12-03).
- Since 0x38's settings path (2026-12-06): r2 + 0x1_62d8 (= B + 0xfe00, the per-id counters; only
  store `0x2e180` in P's initializer `0x2e120`, far 0x3c, called only at `0x3024` in `0x2ff0`) and
  r2 + 0x1_6320 (= P, a second pointer to it; only store `0x2dc08` in `0x2dbd8`, far 0x34, called
  only at `0x3020` in `0x2ff0`); `0x2ff0` is reached only from the init `0x3100` (§5.5). With 0x75:
  r2 + 0x1_62e0 (= 0x64_01f1_c000, the DVD table F; only store `0x2e178`, in `0x2e120`).
- The settings table r2 + 0x1_1cb8 (0x21 words: offset in P << 16 | size, per id) is image data
  that no code writes (census 2026-12-06: no store, copy or clear into r2 + [0x1_1000, 0x1_2000)):
  `Stable`, its words a `table` (`SetTab`) as the far table's are (A8, obligation 7).

### 4.9 Import-shim table (per store; read under the paging lock)
- JT: the count of the import-shim table T = RA [0x102_0001_6720, 0x102_0001_6920) (r2 + 0x1_6720:
  flags halfword, count halfword at +2, 8-byte entries from +8) is at most 0x3f
  (`platform/Hv.dfy`: `JT`, `TCount`). The loops over the entries (`0x2bb48`, `0x2bb98` and the
  reader `0x2a740`) are bounded by the count in memory, so their accesses stay in T only while it
  holds. Every access to T is under 0x6920 (census, §5.5); the count's one writer is `0x2bdf0` in
  `0x2bca8`, which stores count + 1 after checking count < 0x3f, a value-checked store (`StoreV`).
  The count is not an owned cell but a rely-only one of 0x6920 (§5.5): no other thread writes it
  while a thread holds 0x6920. That boot establishes JT is obligation 1, as for J, JR, JS.

## 5. Obligations
### 5.1 Obligations
1. Boot establishes every invariant.
2. For each entry point (the 120 syscalls and every interrupt vector, including the refill handlers)
   and arbitrary attacker inputs: every invariant is preserved, and G1, G3 and G4 hold at every
   instruction.
3. G2: I1, and no HV copy of data from P to untrusted memory.
4. Lock discipline L: every SHARED cell (§5.2) with a runtime write is accessed under a common lock on
   all paths of all entry points, or is on an explicit lockless allow-list.
5. Mutual exclusion of the TLB-register sequence between the two threads of a core (SOFTWARE.md §5), on
   the exact instruction sequence, under the Power axiomatic memory model. If it fails architecturally,
   I3 is stated under the named hardware assumption that sibling threads observe store→load order.
6. The contracts of §5.3 hold for the routines' code; crypto and memcpy last (A11).
7. No HV store modifies the code or the constant ranges (`Stable` in `platform/Hv.dfy`, CONST in
   §5.2): the translator reads instructions from the lifted program, and specs read the constant
   ranges from the image (`Image`).

A result is VERIFIED only if it covers every execution (all paths, all loop iterations).

The per-instruction checks in the generated code:
- at the TLB write, the spec's `check` of I1 (`I1tlb`);
- at every store, `StoreOK` (`platform/Hv.dfy`). Every byte must be one the step may store to
  (`StoreT`), and inside the routine's hole. `StoreT` allows:
  - `FreeStore`: S, the sibling-lock words, raw and crypted memory and the SoC allow-list, which
    hold no invariant;
  - the thread's own stack, and the top of its 8 KB block [h1 + 0x1f00, h1 + 0x2000) above it,
    where only two handlers' parameter homes lie (0x36 `0x4304`, 0x22 `0x937c`; census of every
    access, 2026-12-03, doc/pcvr-design.md §14): writable by its thread, kept by nobody (not in
    `StackR`, so no Rely or `Kept` keeps it and nothing may assume a value stored there);
  - a lock word at the acquire's `stwcx.` and the release's store;
  - the cells protected by a lock the thread holds.

A step that does so keeps J, JR and the stable ranges, so what each thread guarantees implies what
the others assume of it (`Rely`, §5.2).

### 5.4 Status by entry point
The routines verified in Dafny are in `specs/`. `tests/corpus.py` translates and verifies them all,
and checks that the only failure is the expected one (`tests/expected.txt`). Each routine is verified
for every run from a state satisfying its `requires`, with other threads and devices acting as the
rely allows after each step (`Env`, or `EnvV` in a vector without `rely thread`, §5.2).

**Data storage interrupt `0x300`** (`specs/refill.pcvs`). From a state at the vector in which
HSPRG0 and HSPRG1 hold the values set by boot and memory holds the image's dispatch table:
- VERIFIED:
  - every jump goes to an instruction of hv.bin; the one indirect jump (`0x358`) goes through the
    constant table at `0x8c0`;
  - the TLB entry written at `0x11c0` satisfies I1, given the TLB registers as this thread's own;
  - every store satisfies `StoreOK` with no locks held: it goes to `FreeStore`, so G3 and G4 hold,
    and J, JR and the constant ranges are kept;
  - at every exit (`rfid`), SRR0 and SRR1 are those of the interrupt, or SRR1[HV] = 0 (G1).
- OPEN:
  - the instruction storage interrupt `0x400`, which shares the handlers;
  - the precondition: boot setting HSPRG0/HSPRG1 (obligation 1), and the constant ranges kept by
    the other entry points (obligation 7);
  - I3 (obligation 5);
  - G2 for the copies and the registers at exit.
- ASSUMED: A14.

**Shared routines**, verified against their contracts (§5.3), called by contract from the routines
that use them:
- the lock acquire `0x1b0` (`specs/lock.pcvs`), partial correctness: it may spin forever;
- the lock release `0x1e0` (`specs/release.pcvs`), with the lock ownership as ghost state;
- memset `0xad20` (`specs/memset.pcvs`): stores only in [d, d + n);
- the table lookup `0x6_0003_0050` of 0x69 (`specs/far.pcvs`). It takes and releases the lock at
  r2 + 0x1_6e54, and its save and restore helpers `0xa804`/`0xa854` are inlined. Its stack slots
  are lifted (A16).

**System call interrupt `0xc00`, the dispatcher** (`specs/syscall.pcvs`; doc/pcvr-design.md,
Syscalls). From a state at the vector in which HSPRG0 and HSPRG1 hold the values set by boot,
memory holds the syscall table of the image and the boot facts, and no lock is held, under this
thread's rely (`Env`):
- VERIFIED, assuming every target of the table meets the contract `Handler` (`specs/handler.pcvs`):
  - every jump goes to an instruction of hv.bin. The table call `0xb58` goes to one of the table's
    118 distinct words (read from hv.bin), and it is a call by `Handler`;
  - every store satisfies `StoreOK` with no locks held: the save page S (`FreeStore`) and this
    thread's stack (the push of r2 at h1 + 0x1ef8);
  - at every exit (`rfid` at `0xa0c`, `0xa58`, `0xb00`, `0xb98`, `0xbf4`), `ExitOK` holds (G1);
  - the five exits are reachable (mutation tests).
- OUT OF SCOPE: the panic `0x218` (§1).
- OPEN: the precondition (obligations 1 and 7, as for `0x300`), and G2.

**Syscall handlers**, each verified against `Handler`, the contract the dispatcher assumes: the
dispatcher's state at the handler (r1, r2 and LR as the dispatcher sets them, r13 = HSPRG0, no lock
held, the boot facts). It must return to `0xb5c` with r1, r13 and LR unchanged, no lock held,
memory kept outside this thread's stack below the pushed r2, and `ExitOK` (G1):
- VERIFIED (56 syscalls, 54 distinct handlers; `specs/getversion.pcvs`, `handlers.pcvs`,
  `farstubs.pcvs`, `farlocks.pcvs`, with the shared routines of `helpers.pcvs`):
  - 0x00 (HvxGetVersion), 0x03, 0x06, 0x07, 0x0a, 0x0e, 0x31, 0x32, 0x53, 0x58, 0x5a, 0x5c, 0x77:
    no calls;
  - 0x01, 0x09, 0x0d, 0x44: stores to SoC registers, all on the allow-list (§3.4); 0x08 reads one;
  - 0x04, 0x0c (TLB and cache maintenance), 0x0b (zeroes the kernel's page, checked to lie in
    [0x4_0000, 0x2000_0000)), 0x34 (copies 20 bytes into the kernel's buffer, checked likewise);
  - 0x3a: hashes the key area by SHA (A11) into a digest in its own frame (a `buffer`,
    doc/pcvr-design.md, Syscalls §9) and copies r4 <= 0x14 bytes of it to the kernel's buffer by
    memcpy (A11);
  - 0x05: copies a page between two kernel buffers by memcpy (A11), both checked inline as KBuf
    checks them, then invalidates its TLB entries;
  - 0x52 (HvxKeysExGetKey): copies a key into the kernel's buffer by memcpy (A11), its length
    bounded by the kernel's length word; the key's length word, read through the key area's
    pointer (set at run time), is left arbitrary (`havoc`);
  - through the far-call stubs: 0x10, 0x23 (always the panic), 0x45, 0x46, 0x47, 0x6f, 0x70, each
    with its far function; 0x69, which calls the table lookup `Far` with a pointer into its frame;
  - far functions that take the lock `0x6e50` or `0x6e54` (Lock and Release by contract) and store
    to the cells it owns (`OwnedCell`) or copy into the kernel's buffer (checked by `0x29d8`):
    0x43, 0x5e, 0x5f, 0x60, 0x66, 0x67, and 0x6e (hashes an entry of a table into the kernel's
    buffer by SHA, A11, under the lock `0x6668`). 0x5f, 0x66 and 0x6e save and restore through the
    helpers `0xa80c`/`0xa85c` (inlined);
  - 0x0f: under the lock `0x6920`, reads the PTE of a kernel page and its NIB nibble (the page
    table at RA 0x168_01f5_0000, SOFTWARE.md; the values left arbitrary, `havoc`) and returns them
    combined; its callee 0x29838, which writes into the caller's frame, is inlined;
  - 0x25 (HvxFsbInterrupt): the bus retrain, fixed stores to the FSB registers (§3.4; FINDINGS D6);
  - 0x26 (HvxLockL2): the replacement-management range registers and L2RMTSetup (§3.4; FINDINGS
    D7), under the lock 0x6aa8;
  - 0x6c: checks a kernel buffer's AES-CMAC under a key of the key table against the kernel's MAC,
    under 0x6668 (CmacAes, CmpCt, A11; the MAC in its frame); stores nothing else;
  - 0x6a: decrypts a 16-byte key from the kernel with AES-CTR (AesKey, AesCtr, A11) under a key
    of the key table and stores it into key-table entry r3 < 16, under the key lock 0x6668 (owned
    cells, §5.5; the table's pointer a boot fact, §4.8);
  - 0x40: encrypts one 16-byte block from the kernel's buffer to the kernel's buffer with AES-128
    under a key in the key area (AesKey, AesBlock, A11; the context and block in its frame);
  - 0x2f (HvxDvdAuthClearDiscAuthInfo): under the DVD lock `0x6e50`, clears the DVD state (owned
    cells, §5.5), 0x270 bytes of it by memset into owned cells;
  - 0x1b (HvxAbandonImageLoad): under the paging lock `0x6920`, clears the state byte D+0x34 of
    region descriptor r3 < 2 (an owned cell, §5.5);
  - 0x6d: AES-128 in counter mode over a kernel page (256 blocks), with the key r3 < 0x10 of the
    key table, expanded under the lock `0x6668` into a context in its frame (AesKey, AesBlock:
    A11; the context and the counter are `buffer`s);
  - 0x21: under the lock `0x62c0`, invalidates the TLB entries of a list of pages read through a
    pointer the HV sets at run time (those loads left arbitrary, `havoc`);
  - 0x20 (HvxDeleteUserMode) and 0x1f (HvxCreateUserMode), under the lock `0x62c0`: the stores
    to the user-context roots (JR, §4.7) and to the SLB tables (JS, §4.6) are value-checked stores
    (`StoreV`, doc/pcvr-design.md §10), their A words owned cells (§5.5). 0x1f stores the root
    from KBuf (a 4 KB-aligned page below 0x2000_0000), draws its ID with RC4 (`Rc4`, A11) and
    builds the 32 SLB entries in its frame before copying them; its privilege test `Priv`
    (`0xb100`) is verified through the far-call stub.
  - 0x3c (HvxKeysHmacSha): fetches a key into its frame (0x5348, inlined: a key of the key area by
    id, through its boot-fact pointers, §4.8, or for id 0 the kernel's 16 bytes encrypted in place
    by AesKey and AesBlock, A11), then HMAC-SHA-1 (`HmacSha`, A11) over up to three kernel ranges,
    the MAC to the kernel's buffer (KBuf) passed on the stack. Uses doc/pcvr-design.md §11 (two
    holes, live slots) and `stackargs`. The key copies take no lock (FINDINGS D9).
  - 0x3e and 0x3f (two-key 3DES and DES, ECB or CBC): the key as 0x3c (0x3e extends it to 24
    bytes with bytes 0-7 again, and asks privilege 8 for key 0x1b, `Priv`), odd parity and the
    schedules in the frame, then the cipher over the kernel's buffers (KBuf, the length's low word
    a multiple of 8). The DES routines are assumed (A11) from a footprint census (no global
    stores, no locks, bounded loops, in-place safe).
  - 0x3d (AES-128, ECB or CBC): the key as 0x3c (privilege 8 for key 0x1b), the length's low
    nibble 0; under the paging lock 0x6920 its input and output are translated by `0x2a18`
    (`XBuf`, verified: a kernel address below 0x2000_0000 as KBuf; one in 0x8000_0000-0x9fff_ffff
    through its page's PTE, read twice by `0x29838` and combined, and J of that PTE puts the page in
    free memory; the range must lie inside that one 64 KB page). LPCR[RMI] is cleared around the
    cipher when a buffer's real address has bit 40 (`0x384`, `Rmi`, verified) and set after it
    (A14). Output: block by block (AesBlock) or AES-CBC (`AesCbc`, A11) with the IV a kernel buffer
    (KBuf). The PTE reads rely on the paging lock keeping PTE cells (§5.5).
- FAILS: 0x5d (HvxSetProtectedFlag, `0x6dd8`), at the store `0x6e1c` only (FINDINGS.md D5, the
  protected word written before the lock is taken). The rest of the handler verifies, including the
  stores under the lock at `0x62c4` and the boot-fact pointer (RA 0x102_0001_62d0).
- FAILS, only at their writes to the security settings S = B + 0xf800 (no lock: FINDINGS D5, D15;
  `specs/settings.pcvs`): 0x54 (`0x68d8`: the memset `0x6924`, `0x6930`, `0x6940`), 0x57
  (`0x6bb0`: `0x6c28`), 0x59 (`0x6c98`: `0x6ce8`), 0x5b (`0x6d58`: `0x6dac`), 0x56 (`0x6968`, save:
  `0x69ec`, `0x6a08`, `0x6a18`) and 0x55 (`0x6a50`, load: the memcpy `0x6ae4`, the open `0x6af0`
  in place, `0x6b60`, the memset `0x6b7c`, `0x6b84`, `0x6b88`). Everything else verifies,
  including their callees: the settings mirror `Mirror` (stub `0xb138` → `0x2e4c0`, with
  `0x2e220` inlined), which copies S into P under 0x62c4 and fails only at `0x2e2e0` (P + 0x604,
  FINDINGS D17), `DvdVer` (stub `0xb0b8` → `0x27f08`, P + 0x648 under 0x62c4) and the compare
  `Cmp` (`0x23500`). `Flags` (`0x3830`: the flag word at EA 0x30 and P + 0x610 under 0x665c)
  verifies; of its callers 0x4e, 0x4f and 0x55 are verified, the others still assumed.
- FAILS, only at their writes to the Ex key vault V = B + 0x4000 (no lock: FINDINGS D13;
  `specs/exvault.pcvs`): 0x4e (`0x6240`: the memset `0x628c`), 0x51 (`0x6498`: `0x65ac`,
  `0x65b8`, `0x65c0`; the slot's offset and size from the image's tables, left arbitrary) and 0x4f
  (`0x62c0`, load: the memcpy `0x6354`, the open `0x635c` in place, the memset `0x637c`).
- VERIFIED (`specs/rsa.pcvs`): 0x35 (`0x7978`, the factory response: the kernel's 0x100 bytes
  checked as an RSA signature by `0x38d8`, `RsaVerify`, verified, under one of two image keys;
  then `Flags`, `KeyFlags`, `Mirror`) and 0x3b (`0x51b8`, RSA private crypt with a stored key into
  the kernel's buffer: the output is raw memory below 2^40 even when another thread changes key[0]
  in between, FINDINGS D20).
- VERIFIED (`specs/revoke.pcvs`): 0x48 (`0x2d0f8`, set the image revocation list R = B + 0x8000:
  the kernel's 0x1a8-byte header copied to its frame, up to 0x12 kernel chunks, at most 0x3e80
  bytes in all, copied to R + 0x1c under R's own lock, hashed (SHA-1) and checked against the
  header's RSA signature under either image key; R cleared if invalid).
- VERIFIED (`specs/revlist.pcvs`): 0x64 (`0x2de70`, install a distribution revocation list into
  S0 and seal it back to the kernel) and the routines of the revocation lists: `0x2d400`
  (`RevMac`: SHA-1, then RSA), `0x2d520`/`0x2d6d0` (`RevOpen`/`RevOpenL`: AES unwrap, CBC
  decrypt, RevMac), `0x2d5f8` (`RevSeal`), and memset for a word-aligned destination and a
  64-bit count (`MemsetA`: the low word counts, as the handlers pass the kernel's r4 whole).
- FAILS, only at its lockless writes to the revocation descriptors (§5.5; FINDINGS D21):
  `0x2d7a8` (`RevInstall0`, S0: at S0 + 0x14 and + 0x18; `RevInstall`, S0 or S1: also its three
  writes into D1, hashed HV memory), 0x63 (`0x2dc90`, load a sealed or distribution list: at the
  version := 0xffffffff after a failure, and at D1's header cleared), and 0x65 (`0x2dfe0`, export
  S0: at the copy `0x2e080` and the seal `0x2e0d4`, whose length is S0's, not the kernel's: D21).
- VERIFIED (`specs/license.pcvs`): 0x68 (`0x301c0`, set the license L = r2 + 0x1_6e60 under its
  lock 0x6e54: the kernel's blob copied to its frame, hashed (SHA-1, `0xb4e8`/`0xb4f0`/`0xb4e0`)
  and checked against its RSA signature (`RsaVerify`) and the nonce r2 + 0x1_6e98, which
  `0x30000` (`NewNonce`, RNG) draws anew).
- VERIFIED (`specs/imgkey.pcvs`): 0x61 (`0x2b6d8`, transform an image key: the kernel's
  0x174-byte header copied to its frame, digested (`0x23330`), checked against its RSA
  signature (`0x20680`) and a block of it AES-decrypted into the kernel's buffer, in `0x29a68`,
  `ImgKey`) and `DvdCmp` (`0x24d58`). What the model does not show: the digest's length is the
  kernel's, unchecked in 0x61 (FINDINGS D22).
- VERIFIED (`specs/shim.pcvs`): 0x71 (`0x2be60`, the import-shim table T under 0x6920, §4.9:
  clear, set, unset or append an entry) and its routines: `0x2bb48` (`ShimFind`), `0x2bb98`
  (`ShimClear`), `0x2bbe8` (`ShimSet`), `0x2bc48` (`ShimUnset`), `0x2bca8` (`ShimAdd`: a
  0x2c-byte header read from the kernel, its first block AES-decrypted and checked, then the
  entry appended and the count incremented, JT), the kernel read `0x29968` (`KRead`: per page,
  the address translated by `0x29838`, `Xlate`, then a memcpy into the caller's frame) and the
  PTE helpers `0x57c`, `0x5a8`, `0x297f0`. The count is the same at `0x2bdcc` as at its check
  `0x2bce8` because every callee in between keeps it (`keepst`, doc/pcvr-design.md §16).
- FAILS, only at its write into a key slot (the key area's slots are written with no lock, §5.5;
  `specs/keys.pcvs`): 0x33 (`0x7db0`, generate a random key: the RNG call `0x7e74` over the slot).
  Its callee `0x73c0` (`KeyScan`: the key ids' slots scanned, then `Flags`) and `0x7310`
  (`KeyFlags`: `Flags` by tail calls) verify.
- FAILS, only at its two lockless stores to EA 0x14 and EA 0x10, the latter from the kernel's
  unauthenticated outer header (FINDINGS D19; `specs/bootldr.pcvs`): 0x36 (`0x42d8`, save the
  bootloader chain: the kernel's 0x80-byte outer header into its frame, the buffer's crypted view
  (`KPage`), then five stages checked in the view, each a 16-byte header with its magic and
  length, HMAC-SHA-1 under the HV key, RC4-decrypted in place and its MAC checked; the view
  zeroed on failure and copied back). It verifies as 22 Dafny methods split at cut points
  (doc/pcvr-design.md §20): the head and its stage-0 half, each stage, the joins in stages 1 to 3,
  the shared tail `0x48f8`, the ten error stubs and the error exit `0x4f18`. Its loop at
  `0x4e10` reads far past the frame for r6 = 0x10 (FINDINGS D18): loads only, which no
  obligation covers.
- VERIFIED: 0x50 (`0x63c0`, save the vault: it writes only the kernel's buffer, through its crypted
  view, and its own stack; what it reveals is FINDINGS D14, outside G3/G4), and the routines of the
  blobs (`specs/kbuf.pcvs`): the kernel buffer's crypted view `0x3280` (`KPage`: RNG, then
  `LineCopy`) and its copy back `0x3358` (`KPageOut`, a tail call), `0x398` (`RmiSet`), the seals
  `0x36a8` (`Seal`, 0x4000 bytes) and `0x6828` (`SetSeal`, 0x400) and the opens `0x3760` (`Open`)
  and `0x6760` (`SetOpen`), each for a `BufOK` blob, and `0x2b70` (`SetBump`, loads only).
- VERIFIED: 0x37 (`0x4f90`, save the key vault; `specs/keys.pcvs`): under the lock 0x6a98, the
  kernel buffer's hashed view in the window 0x74 (below), the key area B copied into it (memcpy),
  16 bytes zeroed, sealed in place (`Seal`) and copied back; it writes only the kernel's buffer,
  the window and its own stack. Unlike 0x50's crypted view (FINDINGS D14), the hashed view is not
  readable by the kernel (I1: hashed translations only to K). With it, the routines of the hashed
  views (`specs/kbuf.pcvs`): `0x33d8` (`HPage`: checks the buffer, forms the view with whitening
  2·r5 and copies the buffer in by `LineCopy`) and `0x34b8` (`HPageOut`: checks the view, copies
  it back, a tail call).
- VERIFIED: 0x41 (`0x5b40`, the update-key handler; `specs/update.pcvs`): under the lock 0x6610,
  the kernel buffer's hashed view in the window 0x78 (`HPage`), its header checked (`VerMatch`
  `0x35b0`), a 0x10-byte key derived by `HmacShaS` (A11) from the view, the body decrypted and
  re-encrypted with RC4 in place, a fresh random tail, the view copied back (`HPageOut`). It writes
  only the window, the kernel's buffer and its own stack; it takes no HV state (its +0x10 check
  reads EA 0x10, FINDINGS D19, assumed the worst case). `RangeOK` now also admits an owned hashed
  view (`HViewOwned`), so `writes` routines (memset, `ZeroLines`) may write one.
- VERIFIED: 0x39 (`0x7ea0`, get a key; `specs/getkey.pcvs`): its key, from the key area B (slots
  below 0x39, B + offset from the image's tables), fixed HV data, a fresh nonce (0x42, `0xb0e0`:
  `RevNonce`, under the revocation list's lock), a MAC of B (0x44, `0x3620`: `KeyHmac`), a digest of
  SoC space (0x45, `0x7500`: `FuseDig`), into its frame; optionally encrypted under an RSA key of
  the image (PKCS#1 v1.5 or OAEP for 0x48); then copied to the kernel's buffer after `KBuf` on the
  buffer and the length word. It writes only the kernel's buffer, the revocation list's nonce cells
  (owned) and its own stack. Which keys may leave (G2) is not covered.
- VERIFIED (`specs/dvd.pcvs`): the DVD lock's conditional acquire `0x25970` (`DvdAcquire`, result 0
  or 1) and release `0x25a18` (`DvdRelease`); 0x27 (`0x250b8`, build the NV page: `0x24e50` and
  `0x24f60`, `DvdNv1`/`DvdNv2`, write only the kernel's buffer and their stacks), 0x28 (`0x268a0`,
  verify the NV page into its frame; `0x3570` `IsZero`), 0x29 (`0x26a10`, record the
  authentication page into the DVD state, cells of 0x6e50) and 0x2d (`0x27928`, the next LBA index
  to the kernel's word). PENDING: 0x2b (`0x27cf0`) verifies against a contract of `0x27778`, whose
  own proof needs a fact about owned cells across environment steps, and 0x2e (`0x27a70`) needs the
  DVD state's monitor invariant (doc/paging-design.md); 0x2a, 0x2c, 0x74, 0x76 to do. 0x75
  (`0x267b8` through the stub `0xb1b0`, HvxDvdAuthFcrt): VERIFIED for its table build `0x26620`
  (`FMake`, in the kernel's buffer: FINDINGS D25) and its dispatch (`H75`); its load of the DVD
  table F (`0x26420`, `FLoad`; F's pointer r2 + 0x1_62e0 a boot fact, §4.8) FAILS exactly at its
  fourteen writes into F, hashed HV memory no lock protects (FINDINGS D23).

- 0x38 (`0x7a90`, set a key; `specs/setkey.pcvs`), its sub-operations so far: VERIFIED `0x7498`
  (`KeyChk`, the key area's RSA check), `0x3a00` (`KeyRsa4d`, key 0x4d: an RSA-checked flag) and
  `0x3c50` (`Key46`, key 0x46: under 0x6a98 the buffer's hashed view in the window 0x74, decrypted
  in place, HMACed, RSA-checked, version- and console-checked, then applied); FAIL exactly at their
  lockless writes, as FINDINGS D9, D16, D17 and §5.5 decide: `0x3980` (`KeySet47`, r2 + 0x1_6600),
  `0x3b10` (`KeyDerive`, B + 0xfd80 + 16·i), `0x2e1d0` (`PolicyBits`, B + 0x30, P + 0x630) and
  `0x2e800` (`KeyPolicy`, B + 0xc8, P + 0x602). The settings path (ids 0x1000-0x1020, far
  `0x2e580`, `Settings`, under 0x62c4; P at the offsets of the table r2 + 0x1_1cb8, counters at
  B + 0xfe00 + id) with its callees `0x2d990` (`IdAdd`, id 0: an RSA-signed record into P's id
  table under 0x62f8), `0x2d928`/`0x2d8a0` (`IdFind`, `IdDigOK`), `0x24dd8` (`DvdKey`) and
  `0x2e4c0` called directly (`MirrorD`): VERIFIED but for the expected failures at `0x2e6cc`
  (P + 0x602) and, as `Mirror`, `0x2e2e0` (FINDINGS D17). 0x38 itself (`0x7a90`, `H38`): FAILS
  exactly at its own lockless key-area writes `0x7c6c`, `0x7ca0`, `0x7cac`, `0x7cb4` (the slots of
  ids below 0x39 and 0x44) and `0x7d6c` (the clear of B + 0xfd80), FINDINGS D9.
- ASSUMED (the dispatcher's result depends on them): the other 32 distinct targets (33 entries)
  of the table (corpus 2026-12-07).
  `tests/corpus.py` prints the list. The Lean results below are the work to redo. Blocked so far:
  0x6b and others (stores into the key area at 0x76_01ee_0000 through the pointers
  boot writes at r2 + 0x1_63c0..0x1_6660, §5.5: the census finds most of it written with no lock, an
  open policy question; the key table is under 0x6668, and 0x6b needs crypto contracts and cannot be
  proven as is: its RSA output length comes from key[0], FINDINGS D12), and 0x4e (zeroes 0x4000
  bytes of it); the DVD family 0x2a-0x2e (a contract for the conditional acquire `0x25970`, and the
  crypto routines they call); the routine `0x3830` that several handlers call (writes through the
  boot-fact pointer, RA 0x164_01f1_8610, under the lock `0x665c`: now verified as `Flags`); 0x13, 0x1c and 0x4b (write PTEs: J is checked at each such store
  since §10, but their values depend on the PTE they rewrite, so they need the paging lock's monitor
  invariants, §4.3-4.4, e.g. that every PTE in [D.lo, D.hi] has selector 0 or 3 before 0x13 sets its
  valid bit); 0x73 jumps (`bctr`) to an address it loads from a table whose pointer is at r2 +
  0x1_6ad8, set at run time: it needs a fact about that table first.

#### Results of the Lean development (branch `lean`, to redo in Dafny)
The text below is that branch's §5.4, unchanged. Its names (`hv.rely`, `Refill.refill`, `Hv/*.lean`)
and the documents it cites (PROOF.md, SYM.md) are on that branch.

**Data and instruction storage interrupts `0x300`, `0x400`** (`Refill.refill`, `Hv/Refill.lean`;
the two vectors share the handlers): from a state at either vector in
which HSPRG0 and HSPRG1 hold the values set by boot and memory holds the image on the constant
ranges, for every run, with other threads and devices acting as `hv.rely` allows after each step:
- PROVEN: every step before an exit is defined (no undefined operation, every jump to an instruction
  of hv.bin; the one indirect jump goes through the constant table at `0x8c0`); every TLB entry
  written satisfies I1, given the TLB registers as this thread's own; every store goes to
  `hv.freeStore`, so G3 and G4 hold and J, JR and the constant ranges are kept; at every exit
  (`rfid`), SRR0 and SRR1 are those of the interrupt, or SRR1[HV] = 0 (G1).
- The precondition: HSPRG0 and HSPRG1 are written only by boot (`0x1934`, `0x1944`, checked over
  `data/pcode.json`); that boot sets them as stated is obligation 1, and that no code writes the
  constant ranges is obligation 7 for the other entry points. Both OPEN.
- OPEN: I3 (obligation 5, the sibling lock: the proof treats the shared TLB registers as the
  thread's own); G2 for the copies and the registers at exit (the vector stores the interrupted
  context's registers, DAR, DSISR, SRR0/SRR1, LR and CR to S, and restores r1, r3–r5, r13, CR0 and
  CTR before `rfid`; stating that nothing read from P reaches the kernel needs an information-flow
  formulation, not yet in the framework).
- ASSUMED: A14, and J and JR in the memory left by others (`hv.rely`), which holds as long as every
  entry point keeps them.

**The other interrupt vectors** (`Vectors.vectors_ok`, `Hv/Vectors.lean`): `0x200`, `0x380`,
`0x480`, `0x500`, `0x600`, `0x700`, `0x800`, `0x900`, `0x980`, `0xd00`, `0xf20`, `0x1600`, `0x1700`,
`0x1800`, from a state at one of them with the same precondition as the refill.
- PROVEN: every step before an exit is defined and stores only to `hv.freeStore`. Every `rfid`
  satisfies `hv.ExitOK` and the `hrfid` of `0x980` satisfies its HSRR form (G1). The FP and
  vector unavailable interrupts (`0x800`, `0xf20`) return to the interrupted context with MSR[FP],
  resp. MSR[VEC], set from this thread's flags in S, which `hv.ExitOK` allows. `0x200`, `0x380`,
  `0x480`, `0x1600` and `0x1800` panic (`0x218`, out of scope). The others pass the interrupt to
  the kernel's handler with SRR1 = 0x1030 (HV = 0).
- Not covered: the system reset `0x100` (thread wake-up).

**Syscalls `0xc00`** (`Syscall.syscall`, `Hv/Syscall.lean`): for thread `h1`, from a state at
`0xc00` with HSPRG0/HSPRG1 as set by boot and the constant ranges (now including the syscall table)
held, for every run under `hv.relyT h1`, the same per-step and exit properties as above, with stores
to `hv.freeStoreT h1` (also this thread's stack), which keeps the other threads' stacks
(`hv.guarT_stack`).
- Lock ownership (PROOF.md, Locks): from a state holding no lock, every cut point but the panic
  holds no lock, so every handler proven releases what it takes; a thread stores to a lock word only
  at the acquire's `stwcx.` and the release's store; while it owns a lock, the rely keeps the lock's
  word unchanged by the others. ASSUMED for now *(user: to be fixed)*: mutual exclusion, through
  that rely.
- PROVEN: the dispatcher (the table lookup, the fast return and context switch with their SLB
  reloads, the return path, the far calls through `0x77c`) and the handlers of 0x00, 0x03, 0x04,
  0x05, 0x06, 0x07, 0x08, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10, 0x23, 0x31, 0x32, 0x34, 0x45,
  0x3a, 0x44, 0x46, 0x47, 0x52, 0x53, 0x58, 0x5a, 0x5c, 0x5e, 0x66, 0x67, 0x69, 0x6e, 0x6f, 0x70,
  0x77, 0x01 and 0x09 (SoC stores on the allow-list of §3.4), and 0x43, 0x5f, 0x60 (stores to the
  DVD-authentication state under its lock, PROOF.md, Locks)
  (`tools/gen_syscall.py` lists them), and the pieces from the join points of 0x15, 0x17, 0x18,
  0x19, 0x48, 0x71 (their far functions' epilogues, SYM.md E29). Assumed (A11): the contracts of memcpy (used by 0x05, 0x3a
  and 0x52) and SHA (0x3a, 0x6e), hypotheses of `Syscall.syscall`. G2 is not covered: 0x3a, 0x52
  (HvxKeysExGetKey) and 0x6e copy key-derived data out, and whether that is an intended disclosure is Phase 2's
  question. The lock acquire `0x1b0` is passed
  over by its summary (`Lock.call`, PROOF.md, Function summaries), and so is the table lookup
  `0x6_0003_0050` of 0x69 (`Far30050.call`, a summary that itself calls `Lock`). On the fast return (`0x998`, kernel
  r1 = 0), SRR0 and SRR1 come from S, which the kernel can write; SRR1 is loaded as a word, so
  MSR[HV] = 0 at its `rfid`.
- OPEN: the other handlers, a hypothesis of `Syscall.syscall` (`hrest`). An attempt at each
  (SYM.md E16) sorts them by what they need first:
  - summaries of further shared routines (PROOF.md, Function summaries). Proven: the lock acquire
    `0x1b0`, memset `0xad20`, linecopy `0xe14`, the cache flush `0xd7c`, the line zeroing `0x3c4`.
    Also proven: the doubleword copy `0x484`, the word copy `0x4_0002_0520`, memcmp
    `0x4_0002_3500`. Stated as assumed contracts (A11): memcpy `0xa880`, SHA `0x4_0002_2db8`. Still
    to do: RC4 `0x4_0002_3218`, AES `0x200f8`/`0x20108` (SYM.md E24–E26);
  - cut points for loops in the handlers' own bodies, and join points where many paths run the
    same tail (HvxKeysExecute, 0x42 at `0x5f68`, SYM.md E26);
  - stores to HV-private data with no invariant of §4. *(user, 2026-11-30)*: protected memory is
    never modelled as freely writable unless it is intentionally mapped to the kernel, so each area
    gets an invariant (written only under its lock, from defined sources), which needs the
    lock-ownership rely (Phase 4): the security setters 0x57, 0x59, 0x5b, 0x5d (through pointers in image page
    1), the DVD-authentication state (0x43, 0x5f, 0x60: RA 0x102_0001_6e11, 0x102_0001_6e20, …),
    the RC4 state at RA 0x102_0001_6a80 used by the key-vault, settings and revocation load/save
    handlers (0x4f, 0x50, 0x55, 0x56, 0x63–0x65); the DVD state cleared by 0x2f (RA
    0x102_0001_6ba0, 624 bytes); the key vault buffer, through the pointer at RA 0x102_0001_6398,
    cleared by 0x4e (HvxKeysExCreateKeyVault, 0x4000 bytes; 0x54 has the same pattern);

  - stores to HV data that no invariant of §4 names yet. A region descriptor's state byte (D+0x34,
    HvxAbandonImageLoad `0x2a0fc`) is now an owned cell of the paging lock (§5.5); which values it
    may take is still a G3 question for the descriptor invariants (§4.3);
  - stores through pointers read from image page 1 (e.g. the counters of 0x5b, `0x6dac`): which
    cells they reach needs the RO cells' values from boot (obligation 1);
  - the cost of long pieces (SYM.md E19–E26): much reduced; what remains are handlers that run
    long tails on many paths;
  - trap instructions (`twllei`, `tdllei`), not modelled. G2 for the values the proven
  getters return: hv.bin header words (version, flags at 0x30), named status words of image page 1
  and the factory challenge (0x34, copied to the caller's buffer), disclosed on purpose.

### 5.2 Interference by other threads and devices
Memory classes: CONST (code and constant tables) · RO (§4.8) · PRIVATE (this thread's HV stack page) ·
KSHARED (the per-thread HV save page) · SOC (SoC registers) · SHARED (all other HV memory). After every
instruction of the thread under analysis (the environment step `Env`, or `EnvV` in a vector, in
`platform/Hv.dfy`; an instruction's own accesses count as one atomic step):
- KSHARED: every load returns an arbitrary (attacker) value.
- SOC: every load returns an arbitrary trusted value.
- SHARED, no lock held: every load returns an arbitrary value satisfying the invariants of §4.
- SHARED, protected by a lock the thread holds: unchanged by others, who re-establish the monitor
  invariants before they release (justified by L).
- PRIVATE, CONST, RO: unchanged by others.

### 5.3 Contracts of shared routines
| routine (SOFTWARE.md §4) | contract |
|---|---|
| zerochk(p, n) | loads ⊂ [p, p+n) |
| memcmp(a, b, n) | loads ⊂ [a, a+n) ∪ [b, b+n) |
| memset(p, v, n) | stores ⊂ [p, p+n) |
| memcpy(d, s, n) (A11) | stores ⊂ [d, d+n), loads ⊂ [s, s+n); d `BufOK` (A11) |
| linecopy(s, d, k) `0xe14` (A11) | stores ⊂ [d, d+128k), loads ⊂ [s, s+128k) |
| cache flush(ea, len) | no data effect |
| zerolines(p, k) `0x3c4` | stores ⊂ [p, p+128k) |
| sha(…) (A11) | stores ⊂ out[0, outlen) |
| aes_init(ctx, key) (A11) | stores ⊂ ctx[0, 0x160) |
| aes_block(ctx, in, out, dir) (A11) | stores ⊂ out[0, 16) |
| rc4(st, buf, n) `0x23218` (A11) | stores ⊂ st[0, 0x102) ∪ buf[0, n), loads ⊂ the same |

Every routine preserves the callee-saved registers. Precondition: destination ranges are disjoint from
the routine's own stack frame and do not wrap. At call sites: each destination lies inside one HV
object, and copied bytes are attacker data if the source may be.

### 5.5 Protection map (owned cells)
A store to HV data is allowed only to the cells of a lock the thread holds (`OwnedCell` in
`platform/Hv.dfy`, the user's protection map of 2026-11-30); everything else is either free memory
(`FreeStore`, the precise SoC allow-list), this thread's stack, or a lock word at the lock routines'
stores. New cells are added by one rule (2026-12-03, delegated to Claude): a cell goes to lock L
only if every writer of it found in the image holds L (the census of stores at r2 + constant,
`tests/census.py`, then each writer read; the evidence is below), and only the cells some
verified handler needs; a writer that breaks the discipline is a finding, not a reason to widen the map. Cells whose
values an invariant of §4 constrains (J, JR, JS, the region pointers D.lo/D.hi) are not added: a
store to a PTE, root or SLB cell is instead a value-checked store under its lock (`StoreV`,
doc/pcvr-design.md §10), and D.lo/D.hi wait for the monitor invariants.

| Cells (RA) | Lock (bit) | Evidence |
|---|---|---|
| 0x102_0001_6ba0-0x6e50 | 0x6e50 (0x2000) | user, 2026-11-30 (the DVD-authentication state) |
| 0x164_01f1_8678-8680 | 0x62c4 (0x2) | user, 2026-11-30 |
| 0x164_01f1_8614-8618, 0x164_01f1_8638-8650, 0x164_01f1_8700-8780 (P + 0x614, +0x638, +0x700) | 0x62c4 (0x2) | the P census (`tests/pcensus.py`, 2026-12-03, extended 2026-12-06 to P's second pointer r2 + 0x1_6320, the locks 0x62c4 and 0x62f8, indexed stores and `add`-formed copies): written only by the settings mirror `0x2e4c0` and by `0x27f08` (+0x648), both under 0x62c4; P's initializer `0x2e120` (computes P itself; no caller, the boot path) writes other offsets. Not +0x604: also written without the lock (FINDINGS D17). Added 2026-12-03 for `Mirror`, `DvdVer`. |
| 0x164_01f1_8400-8600, 0x164_01f1_8680-8820 (P + 0x400, +0x680 .. +0x820), 0x102_0001_62c8-62cc (r2 + 0x1_62c8), 0x176_01ee_fe00-fe21 (B + 0xfe00) | 0x62c4 (0x2) | 0x38's settings `0x2e580` (2026-12-06): its ids 1, 0x1c and 0x1e write P at the table's offsets (0x400 + 0x200, 0x680 + 4·(count & 0x1f), 0x780 + 0xa0), its count r2 + 0x1_62c8 and its per-id counters B + 0xfe00 + id (id < 0x21), all under 0x62c4; the P census finds no other writer, `tests/census.py` none of r2 + 0x1_62c8, and the key-area census (below) none of B + 0xfe00..0xfe21. Not +0x602 (id 3): also written without the lock (FINDINGS D17). |
| 0x164_01f1_8000-8400 (P's id table) | 0x62f8 (0x4) | the P census (2026-12-06): written by `0x2d990` (0x38's id 0) under 0x62f8, and by `0x2db50` (0x30) without it (FINDINGS D24, an expected failure of 0x30); `0x2dbd8` at boot. |
| 0x100_0000_0030-0034 (the flag word at EA 0x30), 0x164_01f1_8610-8614 (P + 0x610) | 0x665c (0x20) | EA 0x30's only store is `0x3860` in `0x3830`, under 0x665c; P + 0x610 is written by `0x3830` (`0x3878`, under 0x665c) and by `0x2e120` (boot only). Added 2026-12-03 for `Flags`. |
| 0x176_01ee_8004-0xbe9c (the revocation list R + 4, B + 0x8000) | R (0x8000) | the R census of §5.5 (2026-12-03): written only by 0x48 and `0x2d310`, both under the lock word R; added for 0x48. |
| 0x176_01ee_fc00-0xfd40 (the key table, B + 0xfc00) | 0x6668 (0x40) | written by 0x6a (AES-CTR output) and 0x6b (`stb` at 0x30ce8), both under 0x6668; the census of every key-area pointer finds no other writer (below). Added 2026-12-03 for 0x6a. |
| 0x102_0001_000c-0x0020 | 0x6e50 (0x2000) | the DVD state written with 0x1_6e10/0x1_6e14 (already cells of 0x6e50) by `0x25138` and `0x25a18`, under 0x6e50 (taken directly, or kept by the conditional acquire `0x25970`); the one unlocked writer `0x26828` has no caller (initialisation). Added 2026-12-03 for 0x2f. |
| 0x102_0001_66b4, 0x102_0001_66ec (bytes) | 0x6920 (0x80) | D+0x34 of the two region descriptors (§4.3 calls them monitor invariants of the paging lock 0x6920; JD/JA do not constrain +0x34); the only writer, `0x2a0fc` (0x1b), holds 0x6920. Added 2026-12-03 for 0x1b. |
| 0x102_0001_6e60-0x6e9c (the license L and its nonce, r2 + 0x1_6e60, + 0x1_6e98) | 0x6e54 (0x4000) | every access is under 0x6e54: `0x30000` (new nonce), `0x30050` (lookup), 0x67 (`0x30170`) and 0x68 (`0x301c0`); `0x29610`'s `subi r6,r9,0x6e60` is r2 + 0x2_91a0, unrelated (census 2026-12-03). Added for 0x68. |
| 0x102_0001_6720-6722, 0x102_0001_6724-6920 (T's flags and entries; its count 0x6722 is rely-only, below) | 0x6920 (0x80) | T is accessed only by 0x71 (`0x2be60`) and its helpers `0x2bb48`, `0x2bb98`, `0x2bbe8`, `0x2bc48`, `0x2bca8` (only 0x71 calls them), all under 0x6920, and read by `0x2a740` from `0x2a7d0`, which holds 0x6920 from `0x2a81c` (census 2026-12-03). Added for 0x71. |
| 0x102_0001_0338-0x0340, 0x102_0001_0348-0x0350 (the A words of the two user contexts) | 0x62c0 (0x1) | the PTE/context census (2026-12-03, every access to r2 + 0x1_0130..0x1_0350, by an r2-offset scan and the two accessors `0x5d8`/`0x5ec`): written only by 0x1f (`0x31e58`, `0x31e64`) and 0x20 (`0x31ed8`, `0x31edc`), both under 0x62c0; read without the lock by the user-mode refill (`0x1390`). The roots and SLB tables beside them are value-checked (JR, JS). Added 2026-12-03 for 0x1f, 0x20. |

Hashed scratch windows (2026-12-06, for 0x37): RA [0x1ww_0004_0000, 0x1ww_2000_0000) for ww =
0x74, 0x78, 0x7c, as `OwnedCell`s of 0x6a98 (0x400), 0x6610 (0x10) and 0x65e0 (0x8) respectively
(`HWinHeld`). Evidence (census 2026-12-06, every `bl`, `bla`, `b` and `ba` to the routine: far
code calls near routines by absolute branches): a selector-1 EA with a run-time whitening is
formed only by `0x33d8` (the one `lis 0x80` / `ori 0x1` / `rldicr 0x28` sequence in the image;
`0x34b8` only checks one), whose eight callers pass r5 = 0x3a (whitening 0x74: 0x30 at `0x76c8`,
0x37 at `0x5008`, `0x3c50` at `0x3cc0`, `0x293e0` at `0x29478` and 0x72 at `0x307a4`, each after
acquiring 0x6a98), 0x3c (0x78: 0x41 at `0x5c20`, after 0x6610), 0x3e (0x7c: 0x42 at `0x5ff0`,
after 0x65e0) and 0x3d (0x7a: 0x14 at `0x2a2cc`, under the paging lock 0x6920; not yet an owned
window: added with 0x14). No HV data lives at these whitenings (the
persistent ones are 0x02, 0x62, 0x64, 0x68, 0x76). While a handler holds the lock, nobody else
writes its window: 0x37's vault cannot be changed between its copy and its seal, nor 0x42's code
between its signature check and its call (`0x61e8`). The window's physical addresses are the
kernel's and may be those of HV data at other whitenings; in the model these are other locations
(the pathways are incoherent), physically the line's checksum no longer matches the HV's own view,
a lockup at worst (as FINDINGS D14 notes for the crypted views).

Rely-only cells (2026-12-04, for 0x71): T's count, RA [0x102_0001_6722, +2), is in `OwnedR` for
0x6920 (0x80) by the T census above; its stores are value-checked (JT, §4.9), so it is not an
`OwnedCell`.

Rely-only cells (2026-12-03, for 0x3d): the PTE table, RA [0x168_01f5_0000, +0x8000), is in
`OwnedR` for the paging lock 0x6920 (0x80): while a thread holds 0x6920, no other thread writes a
PTE. It is not an `OwnedCell`: a thread's own PTE stores stay value-checked (`StoreV`, J). Evidence,
the PTE census (`tests/ptecensus.py`, each finding then read): a PTE address is formed only by the
helpers `0x2d8` (the table's base) and `0x57c` (a page's entry) or loaded from a region descriptor
(r2 + 0x1_6680, §4.3). Of the functions doing so, the 19 that store take 0x6920 and store only
between its acquire and release (program order); the unlocked ones are `0x2dd8` (fills PTE[0, 0x40))
and `0x22f8` (its `0xee4` rewrites each byte of 64 KB from the table's base with the value just
read, then `dcbst`), both reached only from the one-time init `0x3100`, which `0x1958` calls on
thread 0 during boot (`beql 0x364`, r21 = 0), and the boot code's own stores at `0x19ac`-`0x19f0`.
`0xe14`, called unlocked by `0x3280` and `0x33d8`, copies a page to the page a PTE maps, never to
the table (J excludes a mapping of it: selector 1 with w = 0x68). `0x29760` writes the NIB table
(base + 0x8000, `0x5a8`), outside this range. The census is linear and heuristic: PTE pointers
kept elsewhere in memory, or stores on paths outside the acquire-release order, are not seen.
Needed by `0x29838`, which reads one PTE twice and combines the two reads (with an unlocked writer
the result could mix two entries). The refill handlers read PTEs without the lock (reads are
unaffected). `0x29968`, verified, holds it through its one caller `0x2bca8` (0x71). Still to
check: the lock discipline of `0x29838`'s other callers (`0x29be8`, `0x2afe0`, `0x2bf60`,
`0x2c068`, `0x2c300`, `0x2c4a0`; `0x2a7d0` holds 0x6920), their own proofs' matter.

Not added, with the reason:
- r2 + 0x1_0130 and 0x1_0330 (written by 0x20 under 0x62c0): 0x1_0330/0x1_0340 are JR's roots
  (`RootAddr`), so their writers need J's preservation (G2);
- the PTE and NIB tables (0x1c, 0x4b): J;
- (the DVD state r2 + 0x1_000c-0x1_001f is now in the table above. An earlier note read
  `0x25a18`'s release without a matching acquire as a lock imbalance: wrong, every caller takes
  the lock through the conditional acquire `0x25970`, which returns 1 still holding it.)

A callee given a range (`writes D, N`: memset) may store to free memory or to cells of a lock the
caller holds: its precondition is `RangeOK(h1, own, D, N)`, `RangeFree` or `RangeOwnedE` (D below
2^40 and [RealAddr(D), + N) inside one interval of `OwnedRange`, the map's intervals). The lemma
`RangeStoreOwned` proves each byte of such a range an `OwnedCell`, so `OwnedRange` can only be
smaller than the map, never larger. The assumed memcpy (A11) takes the same disjunction since
2026-12-03 (`0x2e4c0` copies S's counters to P + 0x700 under 0x62c4): a free destination below
2^40, or `RangeOwnedE`.
- the key area at 0x76_01ee_0000 (RA 0x176_01ee_0000, 64 KB, returned by `0x270`): the pointers to
  it at r2 + 0x1_63c0 (+0), 0x1_6398 (+0x4000), 0x1_6628 (+0xf800), 0x1_6630 (+0xfd80) and 0x1_6660
  (+0xfc00, the key table) are written only by the one-time init `0x3100` (reached from the boot
  path, `0x1958` on thread 0, through `0x3f88` and `0x309c8`), each with that one value: cells of
  §4.8, to be added to `Boot`/`BootFacts` with the first handler that stores through them. The
  key table's slots [+0xfc00, +0xfd00) are written under the lock 0x6668 by 0x6a (a key decrypted
  under key-encryption key 0x10 + r4), but 0x38 (`0x7d6c`) clears [+0xfd80, +0xfe00) without it.
  Census (2026-12-03, every load of the five pointers, plus 0x38's `addi r30,r11,0x63c0` route
  at 0x7afc/0x7b20; spot-checked at 0x30cb8-0x30cf8 and 0x6924):
  - the key table [B+0xfc00, B+0xfd40) is written only under 0x6668: 0x6a (AES-CTR output by
    `0xb378` at 0x30b50, 16 bytes at +0x10k, k < 16) and 0x6b (`stb` at 0x30ce8, B+0xfd00 + 0x10k,
    k < 4). It is in `OwnedCell` for 0x6668 (bit 0x40) since 0x6a (2026-12-03); 0x6b
    needs crypto contracts not yet read (`0xb3c0`, `0xb3f8`, `0xb498`, `0xb448`);
  - everything else written is written with no lock by some syscall: the slots [B+0x18, B+0x4000)
    (0x38: memset/memcpy at 0x7ca0/0x7cb4; 0x33 and 0x30 under 0x6a90/0x6a98), [B+0x4000,
    B+0x8000) (0x4e, 0x4f, 0x51), [B+0xf800, B+0xfc00), the security settings of FINDINGS D5 (0x54-0x57,
    0x59, 0x5b; 0x30 under 0x6a98)
    and [B+0xfd80, B+0xfe00) (0x38). No lock covers them, so none are owned cells. Decided
    *(user, 2026-12-03)*: no lockless allow-list; a handler writing them gets a spec that fails
    exactly at those writes, listed in `tests/expected.txt` with its finding (FINDINGS D5,
    D13-D16), as 0x5d's does. Done for 0x4e, 0x4f, 0x51, 0x54-0x57, 0x59, 0x5b (§5.4).
  Every write is bounded by a constant (slot tables at r2 + 0x1_0e48/0x0ec0 and 0x1_0fa4/0x0fc0,
  index checks); none is unbounded. The Ex vault's slots end at V + 0x3cf0 (the table at r2 +
  0x1_0fa4/0x1_0fc0, read 2026-12-03), below R.
- the image revocation list R = B + 0x8000 (2026-12-03): its pointer r2 + 0x1_6328 is written
  only by `0x2dbd8` (far table 0x34, stub `0xb118`, called only from `0x3020` in `0x2ff0`, called
  only by the init `0x3100`), with that one value: a boot fact. The word R is a lock (bit 0x8000,
  taken by `0x1b0`), and [R + 4, R + 0x1c + 0x3e80) are its cells (`OwnedCell`): written only by
  0x48 (`0x2d1b8`, `0x2d1c0`, memcpy `0x2d20c`, `0x2d2a8`, `0x2d2b0`, memset `0x2d2b8`) and by
  `0x2d310` (RNG into R + 4), both under it; read by `0x2d370` under it. Census: every load of r2
  + 0x1_6328 (`0x2d18c`, `0x2d324`, `0x2d388`) and every store through the registers loaded from
  it, every `bla 0x270` (B), and the five-pointer census above.
- the revocation descriptors S0 = r2 + 0x1_6300 and S1 = r2 + 0x1_6340 (2026-12-03): pointer D,
  D + 0x150 and capacity (+0, +8, +0x10) written only by the init `0x2dbd8` (D0 =
  0x8000_0300_01ef_0000, a crypted view, capacity 0x2_0000; D1 = 0x64_01f1_0000, hashed HV
  memory, capacity 0x8000): boot facts. The length (+0x14) and version (+0x18) and D itself are
  written with no lock by 0x63-0x65 and `0x2d7a8`: not owned cells (FINDINGS D21). Census:
  `tests/census.py 0x16300 0x16360`, and every `addi` forming S0 or S1 (`0x2dc18`, `0x2dc48`,
  `0x2dcc0`, `0x2dcd4`, `0x2decc`, `0x2e054`). The HV reads D only to export it (0x65) and
  through D's base `0x280`/`0x294` at boot (page tables): no HV decision depends on the lists.
