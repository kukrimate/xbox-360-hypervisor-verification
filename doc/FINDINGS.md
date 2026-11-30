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

## Decisions (user)
- JP and JH stay invariants; D2 and D4 are their known violations.
- No assumption about image placement is added to exclude D4.
- D5 (unlocked security-setting writes) is a bug unless shown otherwise (2026-11-30).
