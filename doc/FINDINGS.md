# Findings

Defects in hv.bin found so far. All are **pending**: they were found in an earlier, exploratory
analysis and are to be re-established by verification, as a counterexample or as the failing
obligation of an invariant of [SPEC.md](SPEC.md). Each comes with the inputs that trigger it.

None is a privilege escalation. D1 and D2 are kernel-triggerable lockups (inventoried; denial of
service is out of scope, SPEC §1). D2 and D4 violate invariants of the spec; results that use those
invariants are conditional on them.

## D1: HvxEncryptedAllocationReserve accepts size 0
Syscall 0x49 (`0x2b178`) does not reject size = 0. Its final store `PTE[count−1] |= 0x20` then runs with
count = 0, and the offset (0 − 1) · 4 & 0x3fffffffc lands at RA 0x16c_01f5_xxxx: the PTE table's physical
page under whitening 0x6c instead of 0x68. The read-modify-write fails the integrity check: lockup.
Reproducer: VA = 0x8c000000, size = 0; load `0x2b2d8` and store `0x2b2e0` hit RA 0x16c01f52ffc.

## D2: HvxEncryptedAllocationReserve does not bound PA + size
Syscall 0x49 checks PA and size separately, not PA + size ≤ 0x2000_0000. The PPT index then runs past
the 0x4000-byte table: `|= 0x800` read-modify-writes up to RA 0x16a_01f7_03fc (PA 0x1f70000 under
whitening 0x6a, an HV buffer): lockup. The allocation's PTE cells get pages ≥ 0x2000, violating JP
(SPEC §4.2), and releasing the allocation (syscall 0x4c, store `0x2b590`) also writes past the PPT.
Reproducer: PA = 0x1fff0000, size = 0x20000; load `0x2b2a4` and store `0x2b2ac` reach RA 0x16a01f70002.

## D3: HvxUnmapImageRange clears in-use bits of HV pages
Syscall 0x1e (`0x2ae18`) with start = 0x8000_0000 and an end past the boot chain clears the PPT in-use
bits of HV image pages 1–3 and of the KPCR page. Bookkeeping only: re-validation is gated by the signed
commit.

## D4: HvxEncryptedAllocationReserve can start an allocation inside an image chain
Syscall 0x49 accepts any PTE cell that is invalid, has page 0 and a free PPT entry; it does not check
that the cell carries no chain flags. Syscall 0x11 HvxCreateImageMapping (loop `0x2cfdc`–`0x2d034`)
creates image chains of exactly such cells. If an image chain covers part of the Reserve window
VA [0x8c00_0000, 0x8e00_0000), Reserve can start an allocation inside the open chain, violating JH
(SPEC §4.4; counterexample at cell 0xd02). Translations are unaffected (J holds), but the chain
bookkeeping breaks: a later Release zeroes cells the image chain still treats as open (JZ′), image
walkers (syscall 0x1c) walk into allocation cells, and the cell-type separation needed for JC
(SPEC §4.5) is lost. The opposite order is safe: 0x11 requires the cells to be 0. Reaching D4 needs a
signed image whose mapping covers the window.

## D5: the security setters write the security settings without a lock
HvxSecuritySetDetected (0x57, `0x6bb0`) and HvxSecuritySetStat (0x5b, `0x6d58`) read, modify and
write a field of the security settings (the block whose pointer is at RA 0x102_0001_6628):
0x57 ORs bit r3 into the doubleword at +0x28 (`ld`/`or`/`std`, `0x6c20`–`0x6c28`), 0x5b updates
the word at +4·(r3 + 14) (`lwzx`/`stwx`, `0x6da4`–`0x6dac`). Neither takes a lock. Two threads
calling them at once can lose one of the updates, and the kernel controls both threads; whether
the HV's own detections go through the same field is to be checked. HvxSecuritySetActivated (0x59,
`0x6c98`) stores the doubleword at +0x30 without a lock too, a single store that cannot lose
another thread's update by itself. HvxSetProtectedFlag (0x5d, `0x6dd8`) sets or clears bit r3 of the
word at RA 0x102_0001_6618 (`ld`, `or`/`andc`, `std`, `0x6e08`–`0x6e1c`) before it takes the lock
`0x62c4`, under which it then copies that word through the boot-fact pointer: the same unlocked
read-modify-write. Found by the lock-ownership rely (in Lean, branch `lean`, PROOF.md, Locks;
reproduced in Dafny: `specs/h5d.pcvs` fails at the store `0x6e1c` and only there): protected
memory is written only under its lock *(user)*, and these stores hold none. Recorded as a bug
*(user, 2026-11-30)* unless shown otherwise; the rule stays, and these handlers stay unproven.

## D6: HvxFsbInterrupt retrains the bus without a lock
HvxFsbInterrupt (0x25, `0x27f0`) takes no lock and no arguments. It reads, modifies and writes
the FSB LTX control register at RA 0x200_0004_3000 (`0x28a4`-`0x28bc`), starts a retrain at LTX +
0x7120 and polls LTX + 0x7100 (`0x2884`-`0x2898`), and clears the TTX/LTX status registers (+0x3010
from +0x3200, then +0x3200 = 0). The kernel can run it on several threads at once: the
read-modify-write can lose an update and two retrain handshakes can interleave. Every value is a
constant or a SoC read-back, so no HV memory is at stake (its stores are on the SoC allow-list,
SPEC §3.4); the effect is on the bus, which XenonSOC.h does not document. Open: whether the
interleaving can hang or corrupt bus traffic (denial of service is out of scope, SPEC §1; anything
beyond that would matter). Found 2026-12-03 reading the code for the allow-list.

## D7: the L2 RMT check of HvxLockL2 is bypassed by the range registers it also sets
HvxLockL2 (0x26, `0x2910`) writes the kernel's r7 to L2RMTSetup (PMW + 0x300) only if its RMT0 byte, the
default class, has 0 bits set (all 8 ways, CBE Handbook §6.3.2) or at least 4 (`0x2944`-`0x2984`):
the default class keeps at least half the L2. But the same call sets the kernel's DRSR/DRMR/DCIDR
pair (`0x3e0`/`0x3f0`), unchecked, and a range applies to loads and stores with RSR[62] = MSR[DR]
(Handbook §6.3.1.3): with RSR[62] = 0 it matches real-mode accesses, the HV's own. The kernel can
so put an HV address range into a class whose RMT entry (RMT1-7, unchecked) has one way. Effect:
cache allocation only (no memory contents or translations change), so no invariant of SPEC is
broken; it lets the kernel shape the HV's L2 behaviour, e.g. for cache-timing observation of HV
crypto. Recorded as a weakness of the check, not a G-violation. Found 2026-12-03.

## D8: DVD-authentication results carry stale HV stack words to the kernel
Several DVD-authentication paths store a 10-word result into r2 + 0x1_6e28..0x1_6e50 (under the
DVD lock `0x6e50`) by copying 10 words from their frame at r1 + 0x50, of which they initialise
only the first one or two: HvxDvdAuthRecordXControl 0x2a (`0x26b10`, frame 0xa40: `stw` at `0x26c24` only, copy
`0x26c30`-`0x26c40`; also `0x27248`), HvxDvdAuthGetNextLBAIndex 0x2d (`0x27928`, frame 0x90: `0x27990`, copy
`0x2799c`-`0x279ac`; `0x27a00`/`0x27a10`, copy `0x27a20`-`0x27a30`), and the conditional acquire
`0x25970` on its failure path (`0x259ac`-`0x259c4`, copy `0x259d4`-`0x259e4`). HvxDvdAuthGetAuthResults
0x5e (`0x25760`) copies the whole block r2 + 0x1_6e20..0x1_6e50 to the kernel's buffer (KBuf
`0x25840`, copy `0x25868`-`0x25878`). So up to 8 words of HV stack, left there by earlier HV code
at that depth (h1 + 0x150c..0x152f for 0x2a, h1 + 0x1ebc..0x1edf for 0x2d), reach the kernel (G2).
Verified 2026-12-03: the data flow above (no other store to r1 + 0x54..0x77 on those paths, the
callees' frames lie below r1). Open: what can lie at those addresses when the path runs (a stack
history over the other handlers: e.g. 0x3c keeps a decrypted key at h1 + 0x1ea8..0x1eb8, just
below 0x2d's window; deep crypto frames may reach 0x2a's), and so the severity. Also open: 0x5e's
gate (`0x25808`-`0x2582c`: r4 = 0 and the header flags at 0x30).

## D9: lockless key-area writes race with their users (key recovery)
The key area B (r2 + 0x1_63c0 points to it; SPEC §5.5 census) is written without a lock by 0x38, 0x4e,
0x4f, 0x51, 0x54-0x57, 0x59 and 0x5b, while other handlers use it, also without a lock.
- **Derived keys, verified 2026-12-03.** 0x38 (`0x7a90`) derives keys 0xe0-0xe7 into the 0x80
  bytes at `*(r2 + 0x1_6630)` (= B + 0xfd80; call `0x7d4c`) and its sub-op 0xf0 clears them with
  memset (`0x7d6c`), which stores ascending words (`0xad58`-`0xad6c`, no `dcbz` path). HvxKeysAesCbc
  and its siblings 0x3c-0x3f fetch the key byte by byte from there (`0x5498`, `0x54d4`-`0x54e4`).
  Neither path takes a lock. So a 0x3c racing a clear encrypts with 0^4j ‖ K[4j..16]; with known
  data the kernel brute-forces 4 bytes per tear (~2^32 each, last word first), re-deriving the key
  with 0x38 between tries. The kernel was never meant to learn these keys. G2-class leak.
- **Import window, partly verified.** 0x4f (`0x62c0`) copies the kernel's 0x4000 bytes into
  B + 0x4000 (memcpy `0x6354`), decrypts in place (`0x635c`, RC4 then MAC) and clears the area on a
  bad MAC (`0x637c`). The `bl 0x398` around it set an LPCR bit of the calling thread and do a local
  `tlbiel`: no exclusion. HvxKeysRsaPrvCrypt 0x3b (`0x51b8`) signs with key ids 0x100-0x10d taken
  from that area (`0x5244`-`0x527c`) after checking header bits 0x2, 0x80, 0x1 only (no lock, not
  0x100). So a 0x3b during the window uses the kernel's raw bytes, or a genuine blob decrypted with
  a kernel-chosen XOR difference (RC4 is a stream cipher). Reported by the analysis, not yet
  checked by me: that the RSA routine `0x211a8` does not verify its CRT result (then one faulty
  signature factors the modulus); which ids pass the flag test `0x52b0`.
- **Reported, not yet checked:** (1) racing 0x4e/0x4f/0x50 to get a validly sealed blob of
  chosen content (non-atomic test and set of state bit 0x100, `0x62e8`/`0x6388`); (2) the same for
  the anti-rollback blob B + 0xf800 via 0x55/0x56, and a rollback by 0x56 rewriting the counter
  and nonce between 0x55's MAC check and its counter check (`0x6b00`, `0x6b3c`); (3) 0x3b's length
  word re-read by `0x211a8` after the check at `0x52c4` (TOCTOU, store past the kernel buffer);
  (4) torn reads of kernel-writable key slots by 0x3c-0x3f (memcpy's 4-byte stores), which matter
  only if those slots hold provisioned secrets.

## D10: HvxEncryptedSweepAddressRange zeroes one PTE past its range
0x4d (`0x2b5c0`) accepts 64K-aligned start < end in [0x8c00_0000, 0x8e00_0000] (`0x2b5d4`-`0x2b610`)
and zeroes PTE[57c(start)] through PTE[57c(end)] inclusive (`0x2b6a8`, `ble` at `0x2b6b4`), without
a chain or state check. So every sweep also zeroes the first PTE after the range, and end =
0x8e00_0000 zeroes PTE[0xe00], outside the allocator's window: a boot entry (reset code `0x19ac`).
Verified 2026-12-03. J holds (0 is an invalid PTE). Open: the effect (what uses EA 0x8e00_0000;
it also lets 0x49 cross 0xe00, D11).
Breaking a chain (verified 2026-12-06): a sweep from inside an allocation to past its end zeroes
its last cell and leaves its first part open (first flag, no last flag after it: JZ′ and JW of
SPEC §4.4 broken). The chain walks then run past the zeroed cells: 0x1c (`0x29f1c`-`0x29f38`)
from a cell with the first flag sets the low nibble of each cell to 7 until it meets a cell with
the last flag (0x20), with no index bound, and 0x1d's walk (`0x29fe8`-`0x2a060`) zeroes cells and
clears PPT bits likewise. If no later cell has the last flag (e.g. after the images of segment 9
are unmapped), the walk leaves the table at RA 0x168_01f5_8000 and rewrites the low nibbles of
the HV data that follows it (the NIB table, base + 0x8000) until a word with bit 0x20: stores to
HV-private memory the kernel can cause (G3). Not checked: which later cells can be left without a
last flag in practice, and what the rewritten NIB nibbles control.

## D11: HvxEncryptedAllocationReserve does not bound EA + size or PA + size
0x49 (`0x2b178`) checks the start EA in [0x8c00_0000, 0x8dff_ffff], the PA in [0x40000,
0x1fff_ffff] and the size ≤ 0x1ff_ffff (`0x2b18c`-`0x2b1e0`), but neither end. With PA near
0x1fff_0000 and the largest size, it tests and sets bit 0x800 (`0x2b254`, `0x2b2a4`-`0x2b2ac`) in
halfwords up to 0x3fa bytes past the PPT (0x2000 entries at EA 0x6a_01f6_c000), i.e. in the
w = 0x6a hashed view of PA 0x1f70000, and writes PTEs whose page field exceeds 0x1fff (PA ≥
0x2000_0000). Verified 2026-12-03 (the code). A store outside the HV's own cells driven by the
kernel. Open: what the hashed store does to PA 0x1f70000 (SOFTWARE.md: a raw table there) and
what PA ≥ 0x2000_0000 reaches. On the EA side the cells checked stop it at PTE[0xe00] (valid at
boot) unless D10 cleared it first.

**Also from the PTE census (2026-12-03), not yet checked by me** (its main claim, that runtime
PTE writers hold 0x6920, is checked since: SPEC §5.5, `tests/ptecensus.py`): 0x72 (`0x30710`)
writes NIB nibbles under lock 0x6a98 instead of 0x6920 (lost updates through the byte
read-modify-write of `0x29760`); the chain walks of 0x1c (`0x29f30`), 0x1d (`0x2a050`), 0x16's D.hi walk and
`0x2b0a0` have no index bound, so they rely on every chain ending inside the table, which D10
can break; `bctrl` at `0x61e8` (0x42) calls loaded code.

## D12: HvxIptvSetSessionKey's RSA output can overrun its frame and the saved LR
0x6b (`0x30b70`, frame 0x190, no canary) decrypts with RSA key 0x103 or 0x104, at
`*(r2 + 0x1_6398)` + 0xa18 / + 0xda8 (`0x30ba0`-`0x30bc8`), into a 0x100-byte buffer at r1 + 0x70
(`0x30c34`; the saved r30, r31, LR are at r1 + 0x178..0x190). The RSA routine (`0xb3f8` → `0x211a8`
→ `0x20d28`) takes h = key[0] >> 1 from the key itself (`0x211a8`, `0x211b4`), checks only h ≤ 0x20
(`0x20d58`) and writes 16·h bytes of output (`0x20e2c`, before any failure exit, and `0x20e8c`).
0x6b checks only that the kernel's length equals 8·key[0] (`0x30bcc`-`0x30bd8`). So key[0] ∈
[0x22, 0x41] makes the RSA write up to 0x200 bytes from r1 + 0x70: over 0x6b's saved LR and into
the dispatcher's frame. Every exit of 0x6b, also the RSA-failure one, returns through the saved LR
(`0x30d10`). With h = 0x20 the key is read over 0x710 bytes (into key 0x104's slot), so the
attacker who writes key 0x103 chooses p, q, dp, dq, qinv, and likely the output (e.g. dp = dq = 1).
Verified 2026-12-03 (the code above). Who can set key[0]:
- **0x51 (`0x6498`), no race:** for ids 0x103-0x108 it copies exactly the slot size (0x390, flags
  0x290390 at r2 + 0x1_0fc0 + 4·3) from the kernel (`0x6580`-`0x65c0`), including key[0], if header
  bits 0x2, 0x100, 0x1 are set and `0xb100(8)` ≠ 0 (`0x64f8`). `0xb100(n)` (`0x2afb8`) tests the
  word r2 + 0x1_6940 + 4n, which image loading fills (`0x2cde8`) and unloading clears
  (`0x2af6c`-`0x2af80`, `0x2a070`): "a loaded image holds privilege 8", not a check of the caller.
- **0x4f's import window (D9), a race:** its raw copy puts the kernel's bytes at the same address
  while header bit 0x100 is clear.
Confirmed by the user 2026-12-03: a hypervisor compromise (hard to exploit, but serious), found
independently before by others with AI-driven static analysis. Open: which signed images carry
privilege 8; when bit 0x100 is clear on a running system; that the output is chosen (bignum
details). The slot size 0x390 = 56·0x10 +
16 fits h = 0x10 exactly, so the code assumes key[0] = 0x20 and never checks it. Consequence for
the proofs: 0x6b's RSA call needs key[0] ≤ 0x21 and cannot be proven without an assumption
about the contents of key 0x103/0x104 that the code does not maintain.

## D13: a sealed Ex key vault of chosen content (0x4f/0x50 race), then D12 at every boot
The Ex vault V = B + 0x4000 (0x4000 bytes; key ids 0x100-0x10d, slot V + 0x18 + off, the RSA keys
0x103/0x104 at V + 0xa18/+0xda8). Sealing (`0x36a8`): 8 random bytes at [0x10, 0x18), MAC =
HMAC(key at EA 0x20; [0x10, 0x4000) ‖ 0x0712) at [0, 0x10), then RC4 over [0x10, 0x4000) under
HMAC(MAC); opening (`0x3760`) reverses it and compares. State bit 0x100 of the flag word at EA 0x30
("vault present") is set once (0x4e `0x6298`, 0x4f `0x6388`, on both of 0x4f's exits) and never
cleared. Verified 2026-12-03 (the instructions named):
- 0x4f (`0x62c0`) tests 0x2, 0x100 clear, 0x1 without a lock (`0x62cc`-`0x62fc`), then copies the
  kernel's 0x4000 bytes into V (memcpy `0x6354`) and only then opens them in place (`0x635c`: a
  16-byte HMAC, RC4 at `0x37cc`). Until RC4 reaches a byte, V holds the kernel's plaintext there.
- 0x50 (`0x63c0`) tests 0x2, 0x100 set, 0x1 without a lock (`0x63d0`-`0x6400`), copies V as it is
  (`0x6454`) and seals the copy with a fresh MAC (`0x645c`).
So: T1 runs 0x4f(P) and passes its test; T2 runs 0x4e (or a 0x4f with garbage) to completion,
setting 0x100; T1 copies P into V; T3's 0x50 copies V before T1's RC4 reaches the slots it wants
(+0xa18 is reached after ~0xa00 bytes of RC4) and returns a valid blob whose 0x103/0x104 (and
0x105-0x108, which 0x51 gives only to privilege 8) are the kernel's. One attempt per boot (0x100 is
set-once); T1's 0x398/0x3280 page copy before its memcpy widens the window for T2. Every later boot
then loads the blob sequentially by 0x4f, and 0x6b (no flag test, `0x30b70`) runs D12 with the
chosen key[0]: a hypervisor compromise from one won race. Timing not measured.
Reported by the analysis, checked only in part: D9 (3) (0x3b's RSA re-reads key[0] after its check)
is a real TOCTOU with 0x4f's window, 0x4e's memset and 0x51 as writers.
Proved 2026-12-03 (Dafny, `specs/exvault.pcvs`, SPEC §5.4): 0x4e, 0x4f and 0x51 store into HV
memory only at the writes into V named in `tests/expected.txt`; 0x50 stores only into the kernel's
buffer and its own stack.
Checked 2026-12-03, no oracle for the blob key (EA 0x20): HMAC-SHA-1 `0xb458` runs under it at 13
of its 37 call sites. Besides the four blob routines: `0x1bdc` (0xf0 bytes), `0x3d48` (0xef0),
0x36's `0x49d8` (0x30) and `0x4cc4` (0x10: HMAC(K', a fresh RNG nonce), K' a derived key at its
r1 + 0x240, so not the kernel's choice) and 0x41's `0x5ed4` (0x220). No site takes a message of a
blob MAC's length (0x3ff2 for V with 0x0712, 0x3f0 for S) or a kernel-chosen 16 bytes (a blob's RC4
key is HMAC of its 16-byte MAC), so none forges a MAC or yields a blob's RC4 key.

## D14: 0x50 puts the plaintext Ex vault into kernel memory (crypted view)
0x50 makes the kernel's buffer a crypted (selector 3) view with 10 random bits of whitening
(`0x3280`: RNG `0x32f4`, bits 39:30, page copy `0xe14`), copies the plaintext V there (`0x6454`)
and seals it in place (`0x645c`, RC4 at `0x374c`); V includes 0x103/0x104, which 0x52 refuses to
export. Under the memory model crypted memory is never secret and the kernel may install crypted
translations with any w (J), so for the duration of the seal the vault's secrets sit in memory the
kernel can read through its own alias of the same (w, PA) (1 in 1024 per guess, unlimited
retries), or write (a sealed blob of chosen content without D13's race). Verified: the code path.
Confirmed by the user 2026-12-03: the crypted pathway's encryption is a pure function of (w, PA,
data) and coherent within one (w) window (only other pathways or whitenings are incoherent), so a
kernel thread with a crypted translation of the same (w, PA) reads and writes the plaintext during
the seal. Consequences: (a) every Ex-vault secret leaks, including the RSA private keys
0x103/0x104 that 0x52 never exports; (b) writing chosen 0x103/0x104 between the copy (`0x6454`) and
the seal's MAC (`0x3708`) yields a valid blob of chosen content, then D12 at the next boot as in
D13, but with no once-per-boot limit: 0x50 can be repeated without bound. Both need only a race of
the kernel's own two threads against one 0x50 and a guess of 10 bits. The same buffer handling (`0x3280`/`0x3358`)
serves 0x36, 0x4f, 0x55 and 0x56; it accepts any PA in [0x4_0000, 0x2000_0000), also PAs of hashed
HV data (reported, not checked: a sealed write-back over them). The hashed views of `0x33d8` (0x30,
0x37, 0x41, 0x42) accept the same PAs; the kernel cannot read them (I1), and at another HV whitening
of the same PA they break only the line's checksum (SPEC §5.5, 2026-12-06). The proofs of
0x3280/0x3358 (`KPage`, `KPageOut`) take the view as free memory (A3: crypted memory is never
secret), so they cannot see this; G3/G4 hold, the leak is of confidentiality.

## D15: the security-settings blob: chosen content sealed (0x55/0x56 race), and replay
S = B + 0xf800 (0x400 bytes): +0x18 valid, +0x19 update sequence, +0x1c/+0x1e DVD table versions,
+0x20 a kernel token, +0x28 detected, +0x30 activated, +0x38 stat counters; sealed as V (`0x6828`,
opened by `0x6760`). Verified 2026-12-03:
- **Chosen content, a race.** 0x55 (`0x6a50`) copies the kernel's 0x400 bytes into S (`0x6ae4`)
  and then opens them in place (`0x6af0`: a 16-byte HMAC, RC4 from `0x67c4`); 0x56 (`0x6968`) tests
  only S + 0x18 (`0x6984`, which the kernel's bytes supply), sets +0x19 and +0x20, copies S as it is
  (`0x6a20`) and seals it (`0x6a28`). A 0x56 during a 0x55's window returns a valid blob of the
  kernel's settings (detected 0, any activated, any DVD versions) with the current sequence, which
  every later boot loads. D9 (2)'s rollback by 0x56 between 0x55's checks is real, but its window is
  the HMAC (0x56's +0x19 store must land before `0x6b00`), not `0x6b00`-`0x6b3c`.
- **Replay, sequential.** 0x55 accepts a blob if its MAC holds, its counter is the update sequence
  (or seq + 1, `0x6b00`-`0x6b38`) and +0x20 equals the kernel's r5 (`0x6b3c`): any blob sealed under
  the current sequence loads again later. With no monotonic store but the fuses this may be the
  design; it rolls back detected, activated, the stats and the DVD versions.
- Observations, not judged: 0x59 (`0x6ce8`) stores activated whole (0x57 only ORs into detected);
  0x54 (`0x6924`) wipes S whenever not (flag 0x8000 and not flag 0x4), repeatably. The meaning of
  0x8000 (perhaps set by the bootloader) is unknown; worst case *(user)*: it is clear, so the
  kernel resets detected and activated at will, sequentially, and 0x56 then seals the reset. Reported, not checked: 0x76 sub-op 4 (`0x28c40`, lock 0x6ae0)
  reads S's versions and detected during a 0x55 window, unauthenticated.
- Proved 2026-12-03 (Dafny, `specs/settings.pcvs`): 0x55 and 0x56 store into HV memory only at their
  writes into S named in `tests/expected.txt` (0x55 six, 0x56 three).

## D16 (suspected): a lockless derived key gives an AES oracle (key 0x47)
0x38 sub-op 0x47 (`0x3980`, gates F & 2, F & 1 only, reported) writes AES(K, x), K the HV key at
r2 + 0x1_6510 and x 16 kernel bytes, into the key cell r2 + 0x1_6600 without a lock (`0x39c8`-
`0x39e0`); the AES block stores its output as four words, last first (`0x243f0`-`0x24498`,
verified). 0x3d/0x3e fetch that key byte by byte without a lock (D9). As D9: a fetch racing a write
mixes known old words with new ones, so 4 unknown bytes per tear, recovered by brute force; the
next write lands over a known value: an unlimited AES_K encryption oracle. Open: what K protects
(0x3b10's derived keys, 0x41's copy at `0x5bdc`).

## D17 (low): the status page P is written with and without its lock
P = 0x64_01f1_8000 (pointer at r2 + 0x1_62d0, a boot fact). Its writers (tests/pcensus.py, checked
by hand 2026-12-03): under 0x62c4 the settings mirror `0x2e4c0` (+0x614, +0x638, +0x640, +0x700
.. +0x780, and +0x604 through `0x2e220`), `0x27f08` (+0x648), `0x2e580` (+0x602) and 0x5d (+0x678,
D5); without it `0x2e2f8` (+0x600, +0x604 through `0x2e220`, +0x608, +0x60a, +0x618, +0x620, +0x630
through `0x2e1d0`), `0x2e800` (+0x602), `0x9db0` (+0x600), and `0x3830` (+0x610, under 0x665c).
`0x2e2f8` runs on every call of 0x30 (stub `0xb130` at `0x795c`, after the one-shot test at
`0x76fc`), under 0x6a98 only; `0x2e800` is 0x38's sub-op 0x46 (stub `0xb140`). So +0x604 and +0x602
each have a locked and an unlocked writer: a lost update of a status halfword (the vault check of
`0x2e220`, the value `0x2e4c0` reads back at +0x602 for +0x614). Impact: what reads P is not yet
established. The proof owns only the cells with no unlocked writer (+0x614, +0x638-0x650,
+0x700-0x780, +0x678 for 0x62c4; +0x610 for 0x665c); `Mirror`'s store to +0x604 is an expected
failure. Since 2026-12-06 also 0x38's settings (`0x2e580`): +0x400-0x600, +0x680-0x820, written only
by it under 0x62c4 (its store to +0x602, id 3, is the expected failure here); and P's id table
[P, P + 0x400) for 0x62f8 (D24). P also has a second pointer, r2 + 0x1_6320 (a boot fact, written
by `0x2dbd8`), which the census of 2026-12-03 missed; through it only [P, P + 0x400) is written.

The key vault proper (B + 0x18 .. B + 0x4000, ids < 0x4a) is not affected in this way: every write
there needs flag 0x4, set only by 0x35 after an RSA-checked reply to a per-boot challenge
(reported by the analysis of 2026-12-03, not yet checked by me).

## D18 (low): 0x36 with a 16-byte optional buffer reads far past its frame (an HV lockup)
0x36 (HvxKeysSaveBootLoader, `0x42d8`) takes an optional buffer (r5, r6): r6's low word must be
nonzero, a multiple of 16 and at most 0x30 (`0x43ac`-`0x43d0`), so 0x10, 0x20 or 0x30; it keeps
r6 in its parameter home (`0x4304`, `stw r28,0x37c(r1)`). After the four stages verify, it reloads
it (`0x4d60`), subtracts 0x20 (`0x4dcc`) and HMACs 16 bytes at a time from r1 + 0x2a0 until the
low word is 0 (`0x4dd8`-`0x4e14`, `cmplwi r31,0`). For r6 = 0x10 the count is 0x10 - 0x20 =
0xffff_fff0 (low word): about 2^28 HMACs whose input pointer climbs 16 bytes each, out of the frame
and the thread's 8 KB block into hashed memory of other whitenings, where (memory model) the line
checksum fails on refill and the CPU locks up. Verified by reading (2026-12-03). Reachable with any
genuine bootloader chain (the kernel has them). Loads only, so the store proofs cannot see it; no
write, so a denial of service, not a compromise. Intended: r6 = 0x20 (no loop) or 0x30 (one block).

## D19 (assumed high): 0x36 sets the base-version word EA 0x10 from an unauthenticated header
0x36's success path stores the halfwords at +0x2 and +0x4 of the kernel's 0x80-byte outer header
(copied at `0x4344`, read at `0x4ed0`/`0x4ed4`) to EA 0x10 (`0x4ee4`), and a random word with the
update sequence byte to EA 0x14 (`0x4edc`), both without a lock. No check covers the outer header:
the stages start at its +0x7c >= 0x80 (`0x4410`), the HMAC chain takes stage data, the HV key at
r2 + 0x1_63f0 and the 0x30-byte buffer, and the checksum `0xb4c8` the region at +0x7c. EA 0x10 is
written by nothing else (census of every access to EA 0x10-0x17); it is read by `0x1cc8` (returned
with EA 0x2) and by 0x41 (`0x5c8c`: a system update is accepted only if its +0x10 equals EA 0x10;
`0x5ca4`: its bit 0x8000 compared). So a kernel holding a genuine bootloader chain sets EA 0x10 to
any value and thereby chooses which updates 0x41 accepts. What 0x41's check protects is not yet
established. Verified by reading (2026-12-03).

Severity assumed (2026-12-05, user decision): EA 0x10's intended meaning is not known. Taken at
its worst, it is a version floor that should come only from authenticated data, so that the
kernel chooses which system updates 0x41 accepts (a rollback to an older, accepted update among
them). If EA 0x10 is meant to be kernel-settable, D19 is only the lockless writes of D5's kind.
Open: what 0x41's comparison is for, and whether anything else authenticates the update.

## D20 (low): 0x3b checks the key's length, then RSA reads it again: a kernel-buffer overrun
0x3b (HvxKeysRsaPrvCrypt, `0x51b8`) checks r5 == r7 == 8 key[0] (`0x52bc`-`0x52d4`), the input
r4 and output r6 as kernel buffers of r5 bytes (KBuf), and calls RSA private (`0xb3f8` ->
`0x211a8`), which reads key[0] again (`0x211a8`) and writes 16 (key[0] >> 1) bytes, up to 0x200,
to the output (`0x20e2c`, `0x20e8c`). The keys 0x100-0x10d live in the vault V, which 0x51 writes
from the kernel with no lock (D13). A kernel racing 0x51 against 0x3b thus makes the RSA write up
to 0x200 - r5 bytes past its output buffer, which KBuf checked to end at or below physical
0x2000_0000. Verified by reading (2026-12-03). Raw memory below 2^40 holds no HV invariant in the
model (HV memory is reached only hashed), so 0x3b verifies; the overrun can only hit the kernel's
own memory, or what lies at physical 0x2000_0000 and above (not established). The output values
come from the attacker's key (D12).
The RSA footprint census (2026-12-03, delegated, its load-bearing claims spot-checked: the frames
and the argument order) also noted, not yet checked by me: the pool [B + 0xc000, + 0x2800) keeps
CRT intermediates after the private operation (never cleared: `0x20d08`); the PKCS#1 check takes
the expected encoding from a byte of the signature itself (`0x2049c`, buf[0x16]: 0 and 0x1a select
a DigestInfo prefix, anything else none); its length check is on the low word only (`0x20490`)
while the compare `0x23500` counts the full 64 bits (its callers pass bounded lengths); the
correction loop of `0x24870` (`0x24a90`-`0x24a98`) has no evident termination bound.

## D21 (low): 0x65 exports the revocation list without checking the kernel's buffer size
The revocation lists live in D0 (S0 = r2 + 0x1_6300, 0x2_0000 bytes, crypted view of PA
0x1ef_0000) and D1 (S1, 0x8000 bytes, hashed HV memory at 0x64_01f1_0000), with a length (+0x14)
and version (+0x18). Verified by reading and by the proofs (2026-12-03, `specs/revlist.pcvs`):
- **Overrun.** 0x65 (`0x2dfe0`) checks the kernel's size r4 (0x150 <= r4 <= 0x2_0000, 16-aligned)
  and forms a crypted view of r27 = roundup(r4, 128) bytes, then copies S0's length of D0 into it
  (memcpy `0x2e080`, up to 0x2_0000 bytes) and seals that length in place (`0x2e0d4`, RevSeal:
  RNG IV, AES-CBC, wrapped key), with no comparison of S0's length and r4. A kernel passing r4 =
  0x150 makes the HV write up to 0x2_0000 - 0x180 bytes past its buffer through the crypted view:
  over the kernel's other memory, or (D14) hashed HV data, or past PA 0x2000_0000 (not
  established). Only r27 bytes are copied back. The proof fails at `0x2e0d4` (RevSeal's view
  bound) and at the memcpy `0x2e080`. The model takes a crypted view as free (A3) only inside
  its 2^40 window. The view's bits 39:30 are random (KPage, `0x3300`-`0x330c`), and S0's length
  is unbounded in the model, so the copy could leave the window there. In reality the length is
  at most 0x2_0000: its writers are the install `0x2d7a8`, which requires the blob to fit S0's
  capacity (0x63 and 0x64 establish this at their verified calls), and 0x63's failure path (0).
  So the view stays in its window.
- **No lock.** 0x63, 0x64 and their install `0x2d7a8` write S's length and version, and D, with
  no lock. Two racing 0x64 can leave one list's version with another's body; 0x63's S1 path
  writes D1, hashed HV memory. The HV itself reads D only to export it (0x65), so no HV decision
  depends on it.
- **Observations, not judged.** 0x63's failure path zeroes D's header and sets the version to
  0xffffffff (`0x2de2c`-`0x2de40`): every later load fails its version check. A sealed blob's
  block [+0x140, +0x150) (the kernel's r5 and the update sequence r2 + 0x1_6620, which 0x63 checks
  for S0) is AES-CBC encrypted but outside the SHA-1/RSA check (`0x2d400` hashes [+0x150, +len)
  only): flipping IV bits (+0x120) sets it at will. 0x64 accepts any older distribution blob at
  boot anyway (version > 0; no version check if EA 0x30 & 4).
- The kernel's r4 is checked on its low word only (`cmplw` at `0x2deb4`, `0x2e024`) but passed
  whole; every use counts the low word (AES-CBC, SHA-1 `0x22c5c`, memset `0xad48`): no effect.

## D22 (low): 0x61 hashes the kernel's header length unchecked: up to 4 GB read from the HV stack
0x61 (`0x2b6d8`, HvxImageTransformImageKey) copies the kernel's 0x174-byte header (r4 must be
0x174, `0x2b714`) into its frame and passes it to `0x29a68`. That routine digests (`0x23330`,
SHA-1) [hdr + 0x100, + hdr[0x100] - 0x100) before checking the header's RSA signature
(`0x20680`), so the length word is the kernel's, unauthenticated. Verified by reading and by the
proofs (2026-12-03, `specs/imgkey.pcvs`; footprint census of `0x23330` and `0x20680`):
- **The read.** `0x23330` takes the low word of hdr[0x100] - 0x100 as its length. A value below
  0x100 wraps to nearly 2^32, a larger one to that many bytes. The SHA-1 update reads from the
  header in 0x61's frame upward: the rest of the HV stack, then whatever the addresses beyond map
  to. The digest is only compared with the signature's, never returned, so nothing is disclosed.
  The effect is a long stall or a fault in the HV: denial of service.
- **The others bound it.** `0x29a68` has three callers. 0x11's path (`0x2c990`, check at
  `0x2ca34`-`0x2ca44`) and 0x62's path (`0x2b818`, at `0x2b8e4`-`0x2b8f0`) bound the word to
  [0x104, 0x174] first. 0x61 does not.
- **The model does not show it.** Loads are unconstrained in the model (only stores are guarded),
  so 0x61 verifies. `0x23330`'s contract requires its two lengths' low words to sum below 2^32;
  0x61 passes 0 as the second length, so the requirement holds.
- **A latent overrun, excluded.** The SHA-1 update `0x22bd0` writes past its context when the
  buffered count plus the low word of the length reaches 2^32 (census). In `0x23330` that needs
  the first length near 2^32 and a second length. Its two callers pass 0 as the second length
  (`0x29a68`; `0x26b10`, whose first is 0x4cb), and the contract's requirement excludes it.

## D23 (G3; expected effect a lockup): 0x75 loads the DVD table F with no lock; a race moves
## its in-place decrypt out of F
F is 0x4000 bytes of hashed HV memory at 0x64_01f1_c000: its pointer at r2 + 0x1_62e0 is written
once, by the init routine `0x2e120` (`0x2e178`, from `0x298`'s 0x64_01f1_0000 + 0xc000; every
access to the offset in the image, 2026-12-06). Verified by reading (2026-12-06):
- **The load.** 0x75 (`0x267b8`, HvxDvdAuthFcrt) with r3 = 0 runs `0x26420`: unless EA 0x30 has
  0x0100_0000 set and 0x4 clear (`0x26430`-`0x26458`), it copies the kernel's 0x4000 bytes into F
  (memcpy `0x2647c`), HMACs (`0x23060`, key EA 0x20) F's header [F + 0x100, + 0x40) and checks an
  RSA signature over that (`0x38d8`, signature at F). Then it loads k = F + 0x11c (`0x26540`) and
  AES-CBC-decrypts F + k in place, (0x4000 − k) mod 2^32 bytes rounded down to 16 (`0x26594`, key
  EA 0x20, IV F + 0x100), digests the result (`0x22db8`) against F + 0x12c and on a match marks F
  loaded (F[0] = 1). Either way it sets 0x0100_0000 (Flags, `0x26520`), which closes the gate.
- **No lock.** Neither 0x75's chain nor 0x74's (`0x26278`, which reads F through `0x25fb0` and
  `0x26098`) takes any lock but the RNG's and Flags' own (recursive callee census of `0x267b8`
  and `0x26278`). Two threads that both pass the gate (the first load; or every load while EA 0x30
  has 0x4) share F. Thread A copies a genuinely signed table and passes the signature check; thread
  B then copies its own bytes over F; A loads B's k at `0x26540` and decrypts in place at F + k.
- **The write.** k is a 32-bit word, so F + k reaches anywhere in [F, F + 2^32): through whitening
  0x64 the pages above F's end (0x1f2_0000 up), and through 0x65 (the carry) those below. k =
  0xffff_f000, for instance, writes 0x5000 bytes from 0x65_01f1_b000: the 0x64 region's own pages,
  through the wrong whitening. The bytes are a decryption under the HV key at EA 0x20, so they are
  not chosen. No live HV data was found at the matching whitening (0x64's region ends at F's end),
  so the expected effect is an integrity failure at the owner's next read of a page written
  through the other whitening, a lockup (SPEC §5.5, incoherent pathways); under G3 it is a
  kernel-caused HV write regardless. A k just above 0x4000 makes the length nearly 2^32:
  the decrypt runs on until it faults.
- **Also.** B can instead change the body after A's digest check (`0x265cc`): F is then marked
  loaded with the kernel's contents, which 0x74 copies out by index (`0x26050`). And 0x74 reads F
  while a load is in progress, with F + 0x11c and F + 0x118 (its index bound) the kernel's: 16
  bytes from F + k + 32·i go into 0x74's copy of the kernel's buffer, which it copies back
  (`0x263e4`), so from outside F (no HV secret identified there).
- **In the proofs.** 0x75's load (`FLoad`, 2026-12-06) FAILS exactly at its fourteen writes into
  F (the memcpy, the two memsets, the decrypt and the ten header stores; tests/expected.txt): free
  stores to hashed HV memory with no lock (SPEC §5.5). The rest of 0x75 verifies.

## D24 (low): 0x30 appends to P's id table without its lock or its bound
P's id table [P, P + 0x400) (P's second pointer r2 + 0x1_6320, a boot fact): a SHA-1 digest at
P + 0 of [P + 0x14, + 0x3ec), a count at P + 0x14, and 0x3e entries of 16 bytes from P + 0x20 (a
40-bit id, a use count, a word). 0x38's id 0 (`0x2d990`) adds an entry from an RSA-signed record
(the image's key r2 + 0x1_1318) under the lock 0x62f8, and only while the count is below 0x3e
(`0x2db04`). 0x30 adds its own entry through far 0x38 (`0x2db50`, stub `0xb120`, called at
`0x7954`) with neither: no 0x62f8 (it holds 0x6a98) and no check of the count (`0x2db5c`-
`0x2db98`: P + 16·(count + 2) gets the entry, then count + 1).
- Reachability (read 2026-12-06): 0x30 skips the append once EA 0x30 bit 0x2 is set (`0x76fc`);
  only 0x30 sets that bit (`Flags(0x42)` at `0x793c`; every call of `0x3830` listed), none clears
  it, and hv.bin's boot value of the word is 0x8000. 0x38 refuses to run without bit 0x2
  (`0x7a9c`-`0x7ab4`). So the one append runs right after the first 0x30 sets the bit, on the
  count the boot left (`0x2dbd8` only digests the table; if P starts zeroed, count 0: not
  checked). An overrun (count 0x3e: the entry at P + 0x400, over 0x38's setting 1) is then
  unreachable in this image; it would need the table filled before the first 0x30.
- What remains: the bit is set at `0x793c`, before the append at `0x7954`, so a 0x38 id 0 on
  another thread can interleave with it: both read and write the count and a slot, one under
  0x62f8 and one without (a lost update or a shared slot). Both re-digest the table at the end
  (`0x2dadc`, `0x2dbd0`); if a digest is taken while the other thread writes, P + 0 disagrees
  with the table and `0x2d8a0` panics at the next lookup (`0x2d904`): an HV lockup the kernel
  could cause by timing (the interleaving not checked in detail).
The proof keeps [P, P + 0x400) a cell of 0x62f8: 0x30's spec is expected to fail at `0x2db74`
and `0x2db98` (0x30 not yet done).
- Observation (G2, not checked): 0x38's id 0x1e (`0x2e730`-`0x2e7ac`) puts the DVD key (`0x24dd8`,
  r2 + 0x1_0010, under 0x6e50) at +0x80 of the record it copies to P + 0x780, so P + 0x800 holds
  the DVD key. Whether any path discloses P (or the page at P + 0x2000 that `0x2e2f8` fills) to the
  kernel is open (D17: what reads P is not yet established).

## D25 (low): 0x75's table build encrypts up to 4 GB past the kernel's buffer (an HV lockup)
0x75 with r3 = 1 (`0x26620`) builds a DVD table in the kernel's own 0x4000-byte buffer (a KBuf view,
`0x267e8`). Its header checks bound k = +0x11c below (`0x26694`: k >= 0x140) but not above, and
the length is 0x4000 - k (`0x266bc`). For k > 0x4000 it hashes (`0x266e8`, SHA-1) and then
encrypts in place (`0x26744`, AES-CBC under the HV's key at EA 0x20) (0x4000 - k) mod 2^32 bytes
from the buffer + k: raw memory up to 4 GB past the buffer (read 2026-12-06). Raw memory is the
kernel's (A3), so the proof sees no violation (`RawBufW`); the run's end lies past physical memory
(512 MB) or, if raw addresses wrap, reaches the HV's own physical pages without their hashing.
Either way the expected effect is a machine check or an integrity failure: an HV lockup the kernel
can cause at will. Encrypting the kernel's table under the HV key is this path's purpose.

## Decisions (user)
- JP and JH stay invariants; D2 and D4 are their known violations.
- No assumption about image placement is added to exclude D4.
- D5 (unlocked security-setting writes) is a bug unless shown otherwise (2026-11-30).
- Hashed views (crypted views) intentionally mapped into the kernel are untrusted input for the HV:
  writes to them are free, what is read from them is trusted only once checked. A way for the
  kernel to make arbitrary pages trusted is a major fault (2026-12-05).
- D19: EA 0x10's meaning is uncertain; assume the worst case (an authenticated version floor) and
  record the assumption (2026-12-05).
