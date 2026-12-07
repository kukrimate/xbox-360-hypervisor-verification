// The hv.bin platform model and the properties (trusted). Mirrors Hv/Program.lean (realAddr) and
// Hv/Spec.lean (freeStore, storeT, the rely, J, JR, the lock ownership) of the Lean project.
include "../lib/Mem.dfy"

// Real-mode address translation (A2): EA bit 63 bypasses HRMOR, else HRMOR = 0x100_0000_0000.
function RealAddr(ea: bv64): bv64 {
  if ea >> 63 == 1 then ea & 0x3ff_ffff_ffff else (ea & 0x3ff_ffff_ffff) | 0x100_0000_0000
}

// ---- ranges (Spec.lean) ----
predicate InR(a: bv64, lo: bv64, hi: bv64) { lo <= a && a < hi }

// constRanges = stableRanges
predicate Stable(a: bv64) {
  InR(a, 0x100_0000_08c0, 0x100_0000_08e0) || InR(a, 0x102_0001_5fd0, 0x102_0001_61b0) ||
  InR(a, 0x100_0000_0080, 0x100_0000_0084) || InR(a, 0x100_0000_ae80, 0x100_0000_b0b0) ||
  // the settings table of 0x2e580 (0x21 words: P offset, size), image data no code writes (census
  // 2026-12-06: no store, copy or clear into r2 + [0x1_1000, 0x1_2000); SPEC §5.5)
  InR(a, 0x102_0001_1cb8, 0x102_0001_1d3c)
}
// cells written only at boot (Spec.lean bootMem; SPEC §4.8, §5.5): the pointer at r2 + 0x1_62d0,
// the key table's pointer at r2 + 0x1_6660 (written once by 0x309c8 on the boot path), and the
// key area's pointers at r2 + 0x1_63c0, 0x1_6630, 0x1_6628 and 0x1_6398 (written once by 0x3f88 at
// 0x3fc0, 0x3fe8, 0x3fd8, 0x3fc8)
predicate Boot(a: bv64) {
  InR(a, 0x102_0001_62d0, 0x102_0001_62d8) || InR(a, 0x102_0001_6660, 0x102_0001_6668) ||
  InR(a, 0x102_0001_63c0, 0x102_0001_63c8) || InR(a, 0x102_0001_6628, 0x102_0001_6638) ||
  InR(a, 0x102_0001_6398, 0x102_0001_63a0) || InR(a, 0x102_0001_6328, 0x102_0001_6330) ||
  // the revocation lists' descriptors S0, S1 (pointer, pointer + 0x150, capacity; SPEC §5.5)
  InR(a, 0x102_0001_6300, 0x102_0001_6314) || InR(a, 0x102_0001_6340, 0x102_0001_6354) ||
  // the settings counters' pointer r2 + 0x1_62d8 (B + 0xfe00, by P's initializer 0x2e120) and P's
  // second pointer r2 + 0x1_6320 (by 0x2dbd8), both written only on the boot path (SPEC §5.5)
  InR(a, 0x102_0001_62d8, 0x102_0001_62e0) || InR(a, 0x102_0001_6320, 0x102_0001_6328) ||
  // the DVD table F's pointer r2 + 0x1_62e0 (0x64_01f1_c000, by 0x2e120 at 0x2e178)
  InR(a, 0x102_0001_62e0, 0x102_0001_62e8)
}

predicate ValidH1(h1: bv64) { h1 & !0xe000 == 0x6a_01f6_0000 }

// where this thread may store of its own memory: its stack [h1 + 0x200, h1 + 0x1f00) and the top of
// its 8 KB block [h1 + 0x1f00, h1 + 0x2000), where only the handlers' parameter homes lie (census
// 2026-12-03, doc/pcvr-design.md §14). The top is not StackR: nothing keeps it, nobody relies on it
predicate InStack(h1: bv64, a: bv64) { (a - (h1 | 0x100_0000_0000) - 0x200) < 0x1e00 }
// stackRanges h1 as an inRanges test (lo <= a < hi)
predicate StackR(h1: bv64, a: bv64) {
  InR(a, (h1 | 0x100_0000_0000) + 0x200, (h1 | 0x100_0000_0000) + 0x1f00)
}

predicate LockWord(a: bv64) {
  var off := a & 0xfffc;
  (a & !0xffff == 0x102_0001_0000 &&
   (off == 0x62c0 || off == 0x62c4 || off == 0x62f8 || off == 0x65e0 || off == 0x6610 ||
    off == 0x665c || off == 0x6668 || off == 0x6920 || off == 0x6978 || off == 0x6a90 ||
    off == 0x6a98 || off == 0x6aa8 || off == 0x6ae0 || off == 0x6e50 || off == 0x6e54)) ||
  // the revocation list's lock R = B + 0x8000 (its pointer r2 + 0x1_6328 a boot fact; SPEC §5.5)
  a & !0x3 == 0x176_01ee_8000
}

function LockBit(a: bv64): bv16 {
  var off := a & 0xfffc;
  if a & !0x3 == 0x176_01ee_8000 then 0x8000
  else if off == 0x62c0 then 0x1 else if off == 0x62c4 then 0x2 else if off == 0x62f8 then 0x4
  else if off == 0x65e0 then 0x8 else if off == 0x6610 then 0x10 else if off == 0x665c then 0x20
  else if off == 0x6668 then 0x40 else if off == 0x6920 then 0x80 else if off == 0x6978 then 0x100
  else if off == 0x6a90 then 0x200 else if off == 0x6a98 then 0x400 else if off == 0x6aa8 then 0x800
  else if off == 0x6ae0 then 0x1000 else if off == 0x6e50 then 0x2000 else if off == 0x6e54 then 0x4000
  else 0
}

// Lock ownership is ghost state (`own`, a field of the generated method, where Lean keeps it in
// memory at ownBase h1, above every real address). ownNext: the acquire's stwcx. (0x1bc) takes the
// lock at r3 if it stores (RESERVE != 0), the release's store (0x1e8) gives it up.
function OwnNext(pc: bv64, reserve: bv64, r3: bv64, o: bv16): bv16 {
  if pc == 0x1bc then (if reserve & 0xff == 0 then o else o | LockBit(RealAddr(r3)))
  else if pc == 0x1e8 then o & !LockBit(RealAddr(r3))
  else o
}

predicate OwnedCell(o: bv16, a: bv64) {
  // the activation license [r2 + 0x1_6e60, + 0x38) and its nonce r2 + 0x1_6e98, under 0x6e54
  // (written by 0x68 and 0x30000, read by 0x30050 and 0x67, all under it; SPEC §5.5)
  (o & 0x4000 != 0 && 0x102_0001_6e60 <= a && a < 0x102_0001_6e9c) ||
  // the revocation list [R + 4, R + 0x1c + 0x3e80) under its lock R = B + 0x8000: written only by
  // 0x48 (0x2d0f8) and 0x2d310 (the RNG into R + 4), both holding R (SPEC §5.5)
  (o & 0x8000 != 0 && 0x176_01ee_8004 <= a && a < 0x176_01ee_be9c) ||
  (o & 0x2000 != 0 && 0x102_0001_6ba0 <= a && a < 0x102_0001_6e50) ||
  (o & 0x2 != 0 && 0x164_01f1_8678 <= a && a < 0x164_01f1_8680) ||
  // the settings mirror in the status page P (+0x614, +0x638-0x650, +0x700-0x780; P's pointer at
  // r2 + 0x1_62d0 is a boot fact), written only under 0x62c4 by 0x2e4c0 and 0x27f08
  // (tests/pcensus.py, SPEC §5.5); not +0x604, written also without it (FINDINGS D17)
  (o & 0x2 != 0 && (InR(a, 0x164_01f1_8614, 0x164_01f1_8618) || InR(a, 0x164_01f1_8638, 0x164_01f1_8650) ||
                    InR(a, 0x164_01f1_8700, 0x164_01f1_8780))) ||
  OwnedSet(o, a) ||
  // the state bytes D+0x34 of the two region descriptors (r2 + 0x1_6680 + 0x38·i), under the
  // paging lock 0x6920 (SPEC §4.3; their only writer, 0x2a0fc, holds it: doc/SPEC.md §5.4)
  (o & 0x80 != 0 && (a == 0x102_0001_66b4 || a == 0x102_0001_66ec)) ||
  // T's flags and entries (not its count, value-checked: JT), under 0x6920: every access is in 0x71
  // (0x2be60) and its helpers, or in 0x2a7d0 holding it (doc/SPEC.md §5.5)
  (o & 0x80 != 0 && (InR(a, 0x102_0001_6720, 0x102_0001_6722) || InR(a, 0x102_0001_6724, 0x102_0001_6920))) ||
  // the DVD state at r2 + 0x1_000c-0x1_001f, written with 0x1_6e10/0x1_6e14 under 0x6e50 (SPEC §5.5)
  (o & 0x2000 != 0 && 0x102_0001_000c <= a && a < 0x102_0001_0020) ||
  // the key table [B + 0xfc00, B + 0xfd40), B = 0x76_01ee_0000, written only under 0x6668 (SPEC §5.5)
  (o & 0x40 != 0 && 0x176_01ee_fc00 <= a && a < 0x176_01ee_fd40) ||
  // the flag word at EA 0x30 and its copy at P + 0x610 (P = 0x64_01f1_8000, the boot-fact pointer
  // at r2 + 0x1_62d0): written at run time only by 0x3830, under 0x665c (SPEC §5.5)
  (o & 0x20 != 0 && ((0x100_0000_0030 <= a && a < 0x100_0000_0034) || (0x164_01f1_8610 <= a && a < 0x164_01f1_8614))) ||
  // the A words of the two user contexts (r2 + 0x1_0338/0x1_0348, 8 bytes each, after the roots),
  // written only by 0x1f and 0x20 under 0x62c0 (SPEC §5.5)
  (o & 0x1 != 0 && (InR(a, 0x102_0001_0338, 0x102_0001_0340) || InR(a, 0x102_0001_0348, 0x102_0001_0350))) ||
  // the hashed scratch windows of 0x33d8 (HPage: selector 1, whitening 0x74, 0x78, 0x7c, physical
  // addresses [0x4_0000, 0x2000_0000)), each under the one lock all its users hold (SPEC §5.5)
  OwnedWin(o, a)
}
// 0x38's settings (2026-12-06), under 0x62c4: P + 0x400-0x600, +0x680-0x700, +0x780-0x820 (ids 1,
// 0x1c, 0x1e of 0x2e580), its count r2 + 0x1_62c8 and its per-id counters [B + 0xfe00, + 0x21);
// and P's id table [P, P + 0x400) under 0x62f8 (0x2d990). Written at run time only under those
// locks (tests/pcensus.py, SPEC §5.5); not +0x602 (FINDINGS D17), nor what 0x30's append writes
// without 0x62f8 (FINDINGS D24). Opaque as OwnedWin is (H63's expected failure at 0x2de40 timed
// out with these clauses inline, 2026-12-06); SetStore, IdStore and RangeStoreOwned reveal it.
opaque predicate OwnedSet(o: bv16, a: bv64) {
  (o & 0x2 != 0 && (InR(a, 0x164_01f1_8400, 0x164_01f1_8600) || InR(a, 0x164_01f1_8680, 0x164_01f1_8700) ||
                    InR(a, 0x164_01f1_8780, 0x164_01f1_8820) ||
                    InR(a, 0x102_0001_62c8, 0x102_0001_62cc) || InR(a, 0x176_01ee_fe00, 0x176_01ee_fe21))) ||
  (o & 0x4 != 0 && InR(a, 0x164_01f1_8000, 0x164_01f1_8400))
}
// opaque: refuting a store elsewhere then never unfolds it (H63's expected failure at 0x2de40 timed
// out with the clause inline, 2026-12-06); HViewStore reveals it
opaque predicate OwnedWin(o: bv16, a: bv64) {
  HWinHeld(o, a >> 32) && InR(a & 0xffff_ffff, 0x4_0000, 0x2000_0000)
}
// a hashed scratch window (RA bits 63:32) whose lock o holds: 0x74 under 0x6a98 (0x30, 0x37 and
// 0x3c50), 0x78 under 0x6610 (0x41), 0x7c under 0x65e0 (0x42); no other code forms these RAs
predicate HWinHeld(o: bv16, x: bv64) {
  (x == 0x174 && o & 0x400 != 0) || (x == 0x178 && o & 0x10 != 0) || (x == 0x17c && o & 0x8 != 0)
}
// an interval of owned cells [lo, lo + n), for stores by a callee given the range (`writes`):
// each byte is an OwnedCell (proved by RangeStoreOwned), so the list may only be smaller than OwnedCell's
predicate OwnedRange(o: bv16, lo: bv64, n: bv64) {
  (o & 0x80 != 0 && 0x102_0001_6724 <= lo && lo <= 0x102_0001_6920 && n <= 0x102_0001_6920 - lo) ||
  (o & 0x4000 != 0 && 0x102_0001_6e60 <= lo && lo <= 0x102_0001_6e9c && n <= 0x102_0001_6e9c - lo) ||
  (o & 0x8000 != 0 && 0x176_01ee_8004 <= lo && lo <= 0x176_01ee_be9c && n <= 0x176_01ee_be9c - lo) ||
  (o & 0x2000 != 0 && 0x102_0001_6ba0 <= lo && lo <= 0x102_0001_6e50 && n <= 0x102_0001_6e50 - lo) ||
  (o & 0x2000 != 0 && 0x102_0001_000c <= lo && lo <= 0x102_0001_0020 && n <= 0x102_0001_0020 - lo) ||
  (o & 0x2 != 0 && 0x164_01f1_8678 <= lo && lo <= 0x164_01f1_8680 && n <= 0x164_01f1_8680 - lo) ||
  (o & 0x2 != 0 && 0x164_01f1_8700 <= lo && lo <= 0x164_01f1_8780 && n <= 0x164_01f1_8780 - lo) ||
  (o & 0x2 != 0 && 0x164_01f1_8780 <= lo && lo <= 0x164_01f1_8820 && n <= 0x164_01f1_8820 - lo) ||
  (o & 0x2 != 0 && 0x164_01f1_8400 <= lo && lo <= 0x164_01f1_8600 && n <= 0x164_01f1_8600 - lo) ||
  (o & 0x4 != 0 && 0x164_01f1_8000 <= lo && lo <= 0x164_01f1_8400 && n <= 0x164_01f1_8400 - lo) ||
  (o & 0x40 != 0 && 0x176_01ee_fc00 <= lo && lo <= 0x176_01ee_fd40 && n <= 0x176_01ee_fd40 - lo)
}
// inRanges (ownedRanges o) a
predicate OwnedR(o: bv16, a: bv64) {
  OwnedCell(o, a) ||
  (o & 0x1 != 0 && InR(a, 0x102_0001_62c0, 0x102_0001_62c4)) ||
  (o & 0x2 != 0 && InR(a, 0x102_0001_62c4, 0x102_0001_62c8)) ||
  (o & 0x4 != 0 && InR(a, 0x102_0001_62f8, 0x102_0001_62fc)) ||
  (o & 0x8 != 0 && InR(a, 0x102_0001_65e0, 0x102_0001_65e4)) ||
  (o & 0x10 != 0 && InR(a, 0x102_0001_6610, 0x102_0001_6614)) ||
  (o & 0x20 != 0 && InR(a, 0x102_0001_665c, 0x102_0001_6660)) ||
  (o & 0x40 != 0 && InR(a, 0x102_0001_6668, 0x102_0001_666c)) ||
  (o & 0x80 != 0 && InR(a, 0x102_0001_6920, 0x102_0001_6924)) ||
  // the PTE table (SPEC §4.2, §5.5): a rely fact only (not OwnedCell, so a plain store never
  // writes it; this thread's PTE stores are value-checked, StoreV, under the lock); every runtime
  // writer holds 0x6920 (the PTE census, 2026-12-03)
  (o & 0x80 != 0 && InR(a, 0x168_01f5_0000, 0x168_01f5_8000)) ||
  // T's count (JT), likewise: a rely fact only, value-checked under 0x6920 by its one writer 0x2bca8
  (o & 0x80 != 0 && InR(a, 0x102_0001_6722, 0x102_0001_6724)) ||
  (o & 0x100 != 0 && InR(a, 0x102_0001_6978, 0x102_0001_697c)) ||
  (o & 0x200 != 0 && InR(a, 0x102_0001_6a90, 0x102_0001_6a94)) ||
  (o & 0x400 != 0 && InR(a, 0x102_0001_6a98, 0x102_0001_6a9c)) ||
  (o & 0x800 != 0 && InR(a, 0x102_0001_6aa8, 0x102_0001_6aac)) ||
  (o & 0x1000 != 0 && InR(a, 0x102_0001_6ae0, 0x102_0001_6ae4)) ||
  (o & 0x2000 != 0 && InR(a, 0x102_0001_6e50, 0x102_0001_6e54)) ||
  (o & 0x4000 != 0 && InR(a, 0x102_0001_6e54, 0x102_0001_6e58))
}

predicate SocAllow(a: bv64) {
  a >> 16 == 0x200_0005 ||
  (var r := a & !7;
   r == 0x200_0006_1010 || r == 0x200_0006_1198 || r == 0x200_0002_2028 ||
   r == 0x200_0004_4000 || r == 0x200_0004_4100 || r == 0x200_0004_4200 ||
   r == 0x200_0004_6000 || r == 0x200_0004_6100 || r == 0x200_0001_fff0 ||
   r == 0x200_0001_fff8 || r == 0x200_0006_11a0 ||
   // 0x26: L2RMTSetup (PMW + 0x300); 0x25: the FSB TTX/LTX control and status registers (SPEC §3.4)
   r == 0x200_0006_0300 ||
   r == 0x200_0003_3010 || r == 0x200_0003_3200 || r == 0x200_0004_3000 || r == 0x200_0004_3010 ||
   r == 0x200_0004_3200 || r == 0x200_0004_7120)
}

predicate FreeStore(a: bv64) {
  a >> 16 == 0x162_001b || a & !0xc047 == 0x16a_01f6_0000 || a >> 40 == 0 ||
  a >> 40 == 3 || SocAllow(a)
}

predicate FreeStoreT(h1: bv64, a: bv64) { FreeStore(a) || InStack(h1, a) }

// where a step at `pc` of thread h1 (owning `o`) may store
predicate StoreT(h1: bv64, pc: bv64, o: bv16, a: bv64) {
  FreeStoreT(h1, a) || (LockWord(a) && (pc == 0x1bc || pc == 0x1e8)) || OwnedCell(o, a)
}

// ---- J, JR, JS: the per-store invariants of SPEC §4.2, 4.6, 4.7 (opaque) ----
// A plain store (StoreOK) never touches their cells (StoreTNotV), so it keeps them; a store to one
// of their cells is a value-checked store (StoreV, under the cell's lock), checked at the store.
predicate PteAddr(a: bv64) { a & !0x7ffc == 0x168_01f5_0000 }
predicate InK(w: bv64, page: bv64) { w == 0x62 && page == 0x1b }
predicate Jpte(e: bv32) {
  var x := e as bv64;
  var sel := x >> 30; var w := (x >> 22) & 0xff; var page := (x >> 6) & 0xffff;
  x & 8 == 0 || sel == 0 || sel == 3 || (sel == 1 && InK(w, page))
}
opaque ghost predicate J(m: Mem) { forall a :: PteAddr(a) ==> Jpte(Load(m, a, 4) as bv32) }
predicate RootAddr(a: bv64) { a == 0x102_0001_0330 || a == 0x102_0001_0340 }
predicate JRroot(r: bv64) { r == 0 || r & !0x1fff_f000 == 0x8000_0000_0000_0000 }
opaque ghost predicate JR(m: Mem) { forall a :: RootAddr(a) ==> JRroot(Load(m, a, 8)) }
// the SLB tables: 2 x 32 doublewords at RA 0x102_0001_0130 (r2 + 0x1_0130 + 0x100·c); JS: bits
// 15:12 of doubleword k are k mod 16 (SPEC §4.6)
predicate SlbAddr(a: bv64) { a - 0x102_0001_0130 < 0x200 && a & 7 == 0 }
predicate JSent(a: bv64, e: bv64) { (e >> 12) & 0xf == ((a - 0x102_0001_0130) >> 3) & 0xf }
opaque ghost predicate JS(m: Mem) { forall a :: SlbAddr(a) ==> JSent(a, Load(m, a, 8)) }
// the import-shim table T = [r2 + 0x1_6720, + 0x200) (0x71): its count (+2, a halfword) bounds the
// loops over its 8-byte entries from +8, which store into them; JT keeps them in T (SPEC §4.8)
const TCount: bv64 := 0x102_0001_6722
opaque ghost predicate JT(m: Mem) { Load(m, TCount, 2) <= 0x3f }
// the bytes of the cells J, JR and JS constrain: the PTE table, the SLB tables, the two roots
predicate VByte(b: bv64) {
  b & !0x7fff == 0x168_01f5_0000 || b - 0x102_0001_0130 < 0x200 ||
  b - 0x102_0001_0330 < 8 || b - 0x102_0001_0340 < 8 || b - TCount < 2
}
// the guarantee's plain cells are none of them
lemma StoreTNotV(h1: bv64, pc: bv64, o: bv16, b: bv64)
  requires ValidH1(h1) && StoreT(h1, pc, o, b) ensures !VByte(b)
{ reveal OwnedWin(); reveal OwnedSet(); }
// nor are they stable, boot or stack cells
lemma VByteHole(h1: bv64, lo: bv64, len: bv64, b: bv64)
  requires ValidH1(h1) && VByte(b) ensures InHole(h1, lo, len, b) && !StackR(h1, b)
{}
// a value-checked store: one PTE word under the paging lock 0x6920 (bit 0x80), one root or SLB
// doubleword under 0x62c0 (bit 0x1), with a value that keeps the cell's invariant
predicate StoreV(own: bv16, a: bv64, szb: bv64, v: bv64) {
  (szb == 4 && PteAddr(a) && own & 0x80 != 0 && Jpte((v & 0xffff_ffff) as bv32)) ||
  (szb == 8 && RootAddr(a) && own & 0x1 != 0 && JRroot(v)) ||
  (szb == 8 && SlbAddr(a) && own & 0x1 != 0 && JSent(a, v)) ||
  (szb == 2 && a == TCount && own & 0x80 != 0 && v & 0xffff <= 0x3f)
}

// ---- the rely (relyT h1): what other threads and devices may do between two steps ----
ghost predicate Keep(h1: bv64, own: bv16, a: bv64) {
  Stable(a) || Boot(a) || StackR(h1, a) || OwnedR(own, a)
}
// opaque: the generated code never sees the quantifier, only the frame lemmas below use it
opaque ghost predicate Rely(h1: bv64, own: bv16, m: Mem, m': Mem) {
  forall a {:trigger Rd8(m', a)} :: Keep(h1, own, a) ==> Rd8(m', a) == Rd8(m, a)
}
// One environment step, after a step of this thread; `own` is already ownNext of the step.
// The others keep J, JR, JS as this thread does (they are per-store invariants).
method {:axiom} Env(h1: bv64, own: bv16, m: Mem) returns (m': Mem)
  requires (J(m) && JR(m) && JS(m) && JT(m))
  ensures Rely(h1, own, m, m') && (J(m') && JR(m') && JS(m') && JT(m')) && StackKeepX(h1, 0, 0, m, m')
  ensures TKeep(own, m, m')   // a consequence of Rely (RelyTKeep), stated for the generated code

// The T count (0x80's rely-only cell) unchanged while the thread holds 0x80: a `keepst` routine's
// postcondition (doc/pcvr-design.md §16). Kept does not cover it (it is neither Stable nor stack).
ghost predicate TKeep(own: bv16, m: Mem, m': Mem) {
  own & 0x80 != 0 ==> Load(m', TCount, 2) == Load(m, TCount, 2)
}
lemma RelyTKeep(h1: bv64, own: bv16, m: Mem, m': Mem)
  requires Rely(h1, own, m, m')
  ensures TKeep(own, m, m')
{
  reveal Rely(); reveal TCount;
  if own & 0x80 != 0 {
    assert OwnedR(own, TCount) && OwnedR(own, TCount + 1) by { reveal InR(); }
    assert Rd8(m', TCount) == Rd8(m, TCount) && Rd8(m', TCount + 1) == Rd8(m, TCount + 1);
  }
}

// the thread's stack outside [lo, lo + len) unchanged: a consequence of Rely (len = 0) and of a
// callee's Kept, stated transparently so that loads of stack slots see through steps and calls
// (revealed only by routines that read back what they saved)
ghost predicate StackKeepX(h1: bv64, lo: bv64, len: bv64, m: Mem, m': Mem) {
  forall a {:trigger Rd8(m', a)} :: StackR(h1, a) && len <= a - lo ==> Rd8(m', a) == Rd8(m, a)
}

// ---- routine contracts: what a routine keeps of memory (MemPost of gen_routine.py) ----
// Agrees stableRanges m0 m, and AgreesExcept (stackRanges h1) lo len m0 m: the stack as in m0
// outside [lo, lo + len). Opaque; maintained step by step by the lemmas below.
opaque ghost predicate Kept(h1: bv64, lo: bv64, len: bv64, m0: Mem, m: Mem) {
  (forall a {:trigger Rd8(m, a)} :: Stable(a) || Boot(a) ==> Rd8(m, a) == Rd8(m0, a)) &&
  (forall a {:trigger Rd8(m, a)} :: StackR(h1, a) && len <= a - lo ==> Rd8(m, a) == Rd8(m0, a))
}
ghost predicate MemPost(h1: bv64, lo: bv64, len: bv64, m0: Mem, m: Mem) {
  Kept(h1, lo, len, m0, m) && (J(m) && JR(m) && JS(m) && JT(m))
}
// a byte the routine may change without breaking Kept
predicate InHole(h1: bv64, lo: bv64, len: bv64, a: bv64) {
  !Stable(a) && !Boot(a) && (StackR(h1, a) ==> a - lo < len)
}

lemma KeptStackX(h1: bv64, lo: bv64, len: bv64, m: Mem, m': Mem)
  requires Kept(h1, lo, len, m, m') ensures StackKeepX(h1, lo, len, m, m')
{ reveal Kept(); }

lemma KeptRefl(h1: bv64, lo: bv64, len: bv64, m: Mem) ensures Kept(h1, lo, len, m, m)
{ reveal Kept(); }

// a 4-byte load from cells this thread owns is kept by an environment step
lemma RelyLoadKept(h1: bv64, own: bv16, m: Mem, m': Mem, a: bv64)
  requires Rely(h1, own, m, m') && OwnedR(own, a) && OwnedR(own, a + 3) && OwnedR(own, a + 1) && OwnedR(own, a + 2)
  ensures Load(m', a, 4) == Load(m, a, 4)
{ reveal Rely(); }

// Kept's first half alone: a table lemma (`table`) needs only it, and through Kept each of its
// bytes would also instantiate the stack half, with h1 symbolic (0x230 bytes: 52 s, this: 10 s)
opaque ghost predicate KeptSB(m0: Mem, m: Mem) {
  forall a {:trigger Rd8(m, a)} :: Stable(a) || Boot(a) ==> Rd8(m, a) == Rd8(m0, a)
}
lemma KeptKeptSB(h1: bv64, lo: bv64, len: bv64, m0: Mem, m: Mem)
  requires Kept(h1, lo, len, m0, m) ensures KeptSB(m0, m)
{ reveal Kept(); reveal KeptSB(); }

lemma KeptEnv(h1: bv64, own: bv16, lo: bv64, len: bv64, m0: Mem, m: Mem, m': Mem)
  requires Kept(h1, lo, len, m0, m) && Rely(h1, own, m, m')
  ensures Kept(h1, lo, len, m0, m')
{ reveal Kept(); reveal Rely(); }

// The obligation at a store of sz bytes at real address a by the step at pc: every byte is one
// the step may store to (StoreT: the guarantee) and one the routine's frame allows (InHole).
// Opaque: established by `reveal` (small goals) or by RangeStore, used by KeptStore.
opaque ghost predicate StoreOK(h1: bv64, pc: bv64, own: bv16, lo: bv64, len: bv64, a: bv64, sz: bv64) {
  forall b: bv64 :: b - a < sz ==> StoreT(h1, pc, own, b) && InHole(h1, lo, len, b)
}

// a byte of J, JR or JS outside a plain store keeps its value
lemma VKeep(h1: bv64, pc: bv64, own: bv16, lo: bv64, len: bv64, m: Mem, a: bv64, sz: nat, szb: bv64, v: bv64, b: bv64)
  requires (sz == 1 && szb == 1) || (sz == 2 && szb == 2) || (sz == 4 && szb == 4) || (sz == 8 && szb == 8)
  requires ValidH1(h1) && StoreOK(h1, pc, own, lo, len, a, szb) && VByte(b)
  ensures Rd8(Store(m, a, sz, v), b) == Rd8(m, b)
{
  reveal StoreOK(); reveal Store();
  if b - a < szb { StoreTNotV(h1, pc, own, b); }
}
lemma VKeepZ(h1: bv64, pc: bv64, own: bv16, lo: bv64, len: bv64, m: Mem, a: bv64, n: bv64, b: bv64)
  requires ValidH1(h1) && StoreOK(h1, pc, own, lo, len, a, n) && VByte(b)
  ensures Rd8(Zero(m, a, n), b) == Rd8(m, b)
{
  reveal StoreOK();
  if b - a < n { StoreTNotV(h1, pc, own, b); }
}
// a plain store keeps J, JR, JS: their cells are untouched
lemma StoreInv(h1: bv64, pc: bv64, own: bv16, lo: bv64, len: bv64, m: Mem, a: bv64, sz: nat, szb: bv64, v: bv64)
  requires (sz == 1 && szb == 1) || (sz == 2 && szb == 2) || (sz == 4 && szb == 4) || (sz == 8 && szb == 8)
  requires ValidH1(h1) && StoreOK(h1, pc, own, lo, len, a, szb) && (J(m) && JR(m) && JS(m) && JT(m))
  ensures (J(Store(m, a, sz, v)) && JR(Store(m, a, sz, v)) && JS(Store(m, a, sz, v)) && JT(Store(m, a, sz, v)))
  ensures Load(Store(m, a, sz, v), TCount, 2) == Load(m, TCount, 2)
{
  var m' := Store(m, a, sz, v);
  reveal J(); reveal JR(); reveal JS(); reveal JT();
  forall p | PteAddr(p) ensures Jpte(Load(m', p, 4) as bv32) {
    VKeep(h1, pc, own, lo, len, m, a, sz, szb, v, p); VKeep(h1, pc, own, lo, len, m, a, sz, szb, v, p + 1);
    VKeep(h1, pc, own, lo, len, m, a, sz, szb, v, p + 2); VKeep(h1, pc, own, lo, len, m, a, sz, szb, v, p + 3);
  }
  forall p | RootAddr(p) || SlbAddr(p) ensures Load(m', p, 8) == Load(m, p, 8) {
    VKeep(h1, pc, own, lo, len, m, a, sz, szb, v, p); VKeep(h1, pc, own, lo, len, m, a, sz, szb, v, p + 1);
    VKeep(h1, pc, own, lo, len, m, a, sz, szb, v, p + 2); VKeep(h1, pc, own, lo, len, m, a, sz, szb, v, p + 3);
    VKeep(h1, pc, own, lo, len, m, a, sz, szb, v, p + 4); VKeep(h1, pc, own, lo, len, m, a, sz, szb, v, p + 5);
    VKeep(h1, pc, own, lo, len, m, a, sz, szb, v, p + 6); VKeep(h1, pc, own, lo, len, m, a, sz, szb, v, p + 7);
  }
  VKeep(h1, pc, own, lo, len, m, a, sz, szb, v, TCount); VKeep(h1, pc, own, lo, len, m, a, sz, szb, v, TCount + 1);
  assert Load(m', TCount, 2) == Load(m, TCount, 2);
}
lemma ZeroInv(h1: bv64, pc: bv64, own: bv16, lo: bv64, len: bv64, m: Mem, a: bv64, n: bv64)
  requires ValidH1(h1) && StoreOK(h1, pc, own, lo, len, a, n) && (J(m) && JR(m) && JS(m) && JT(m))
  ensures (J(Zero(m, a, n)) && JR(Zero(m, a, n)) && JS(Zero(m, a, n)) && JT(Zero(m, a, n)))
  ensures Load(Zero(m, a, n), TCount, 2) == Load(m, TCount, 2)
{
  var m' := Zero(m, a, n);
  reveal J(); reveal JR(); reveal JS(); reveal JT();
  forall p | PteAddr(p) ensures Jpte(Load(m', p, 4) as bv32) {
    VKeepZ(h1, pc, own, lo, len, m, a, n, p); VKeepZ(h1, pc, own, lo, len, m, a, n, p + 1);
    VKeepZ(h1, pc, own, lo, len, m, a, n, p + 2); VKeepZ(h1, pc, own, lo, len, m, a, n, p + 3);
  }
  forall p | RootAddr(p) || SlbAddr(p) ensures Load(m', p, 8) == Load(m, p, 8) {
    VKeepZ(h1, pc, own, lo, len, m, a, n, p); VKeepZ(h1, pc, own, lo, len, m, a, n, p + 1);
    VKeepZ(h1, pc, own, lo, len, m, a, n, p + 2); VKeepZ(h1, pc, own, lo, len, m, a, n, p + 3);
    VKeepZ(h1, pc, own, lo, len, m, a, n, p + 4); VKeepZ(h1, pc, own, lo, len, m, a, n, p + 5);
    VKeepZ(h1, pc, own, lo, len, m, a, n, p + 6); VKeepZ(h1, pc, own, lo, len, m, a, n, p + 7);
  }
  VKeepZ(h1, pc, own, lo, len, m, a, n, TCount); VKeepZ(h1, pc, own, lo, len, m, a, n, TCount + 1);
  assert Load(m', TCount, 2) == Load(m, TCount, 2);
}

// The size comes twice, as a nat (for Store) and as a bv64 (for StoreOK), tied by literal cases:
// a contract with `sz as bv64` becomes Z3's int2bv, which matched the caller's 8bv64 fact 6x slower
// and timed out in the far function (in the spike, doc/dafny-spike-report.md).
lemma KeptStore(h1: bv64, pc: bv64, own: bv16, lo: bv64, len: bv64, m0: Mem, m: Mem, a: bv64, sz: nat, szb: bv64, v: bv64)
  requires (sz == 1 && szb == 1) || (sz == 2 && szb == 2) || (sz == 4 && szb == 4) || (sz == 8 && szb == 8)
  requires Kept(h1, lo, len, m0, m)
  requires StoreOK(h1, pc, own, lo, len, a, szb)
  requires ValidH1(h1) && (J(m) && JR(m) && JS(m) && JT(m))
  ensures Kept(h1, lo, len, m0, Store(m, a, sz, v)) && (J(Store(m, a, sz, v)) && JR(Store(m, a, sz, v)) && JS(Store(m, a, sz, v)) && JT(Store(m, a, sz, v)))
  ensures TKeep(own, m, Store(m, a, sz, v))
{
  StoreInv(h1, pc, own, lo, len, m, a, sz, szb, v);
  reveal Kept(); reveal StoreOK(); reveal Store();
  var m' := Store(m, a, sz, v);
  forall b | Stable(b) || Boot(b) || (StackR(h1, b) && len <= b - lo) ensures Rd8(m', b) == Rd8(m0, b) {
    assert !InHole(h1, lo, len, b);
    assert b - a >= szb;
  }
}

// a value-checked store (StoreV) keeps Kept (its cell is no stable, boot or stack cell) and J, JR, JS
lemma KeptStoreV(h1: bv64, own: bv16, lo: bv64, len: bv64, m0: Mem, m: Mem, a: bv64, sz: nat, szb: bv64, v: bv64)
  requires (sz == 2 && szb == 2) || (sz == 4 && szb == 4) || (sz == 8 && szb == 8)
  requires ValidH1(h1) && Kept(h1, lo, len, m0, m) && (J(m) && JR(m) && JS(m) && JT(m)) && StoreV(own, a, szb, v)
  ensures Kept(h1, lo, len, m0, Store(m, a, sz, v)) && (J(Store(m, a, sz, v)) && JR(Store(m, a, sz, v)) && JS(Store(m, a, sz, v)) && JT(Store(m, a, sz, v)))
  ensures StackKeepX(h1, 0, 0, m, Store(m, a, sz, v))  // no stack cell either
{
  var m' := Store(m, a, sz, v);
  assert forall b: bv64 :: b - a >= szb ==> Rd8(m', b) == Rd8(m, b) by { reveal Store(); }
  assert forall b: bv64 :: b - a < szb ==> !Stable(b) && !Boot(b) && !StackR(h1, b) by {
    forall b: bv64 | b - a < szb ensures !Stable(b) && !Boot(b) && !StackR(h1, b) {
      assert VByte(b); VByteHole(h1, lo, len, b);
    }
  }
  assert Kept(h1, lo, len, m0, m') by { reveal Kept(); }
  // the stored cell reads back v; every other cell of J, JR, JS lies outside the store
  assert Load(m', a, sz) == v & (if sz == 2 then 0xffff else if sz == 4 then 0xffff_ffff else 0xffff_ffff_ffff_ffff) by { reveal Store(); }
  reveal J(); reveal JR(); reveal JS(); reveal JT();
  forall p | PteAddr(p) ensures Jpte(Load(m', p, 4) as bv32) {
    if !(szb == 4 && p == a) { assert p - a >= szb && a - p >= 4; }
  }
  forall p | RootAddr(p) || SlbAddr(p) ensures (RootAddr(p) ==> JRroot(Load(m', p, 8))) && (SlbAddr(p) ==> JSent(p, Load(m', p, 8))) {
    if !(szb == 8 && p == a) { assert p - a >= szb && a - p >= 8; }
  }
  if !(szb == 2 && a == TCount) { assert TCount - a >= szb && a - TCount >= 2; assert Load(m', TCount, 2) == Load(m, TCount, 2); }
}

// read over write, for hints that follow a buffer in memory across its stores
lemma StoreFacts(m: Mem, a: bv64, sz: nat, szb: bv64, v: bv64)
  requires (sz == 1 && szb == 1) || (sz == 2 && szb == 2) || (sz == 4 && szb == 4) || (sz == 8 && szb == 8)
  ensures forall b {:trigger Rd8(Store(m, a, sz, v), b)} :: b - a >= szb ==> Rd8(Store(m, a, sz, v), b) == Rd8(m, b)
  ensures sz == 8 ==> Load(Store(m, a, sz, v), a, 8) == v && Rd8(Store(m, a, sz, v), a + 6) == ((v >> 8) & 0xff) as bv8
{ reveal Store(); }

// a load just after a store of the same size reads the value back
lemma StoreLoad(m: Mem, a: bv64, sz: nat, v: bv64)
  requires sz == 4 || sz == 8
  ensures Load(Store(m, a, sz, v), a, sz) == (if sz == 4 then v & 0xffff_ffff else v)
{ reveal Store(); }
// a 4- or 8-byte load apart from a store (of any size) reads what was there before it
lemma StoreLoadFrame(m: Mem, a: bv64, sz: nat, v: bv64)
  requires sz == 1 || sz == 2 || sz == 4 || sz == 8
  ensures forall b: bv64, n: nat {:trigger Load(Store(m, a, sz, v), b, n)} ::
    (n == 4 || n == 8) && b - a >= sz as bv64 && a - b >= n as bv64 ==> Load(Store(m, a, sz, v), b, n) == Load(m, b, n)
{
  forall b: bv64, n: nat | (n == 4 || n == 8) && b - a >= sz as bv64 && a - b >= n as bv64
    ensures Load(Store(m, a, sz, v), b, n) == Load(m, b, n)
  {
    StoreFacts(m, a, sz, sz as bv64, v);
    assert forall i: bv64 :: i < n as bv64 ==> (b + i) - a >= sz as bv64;
  }
}
// a load from this thread's stack is kept by a step that keeps the stack (Env, a call's
// StackKeepX outside its hole): the caller's stack arguments of a `stackargs` callee
// an 8-byte stack load outside a callee's hole [lo, lo + len) reads the same after the call
lemma CallLoadKept(h1: bv64, lo: bv64, len: bv64, m: Mem, m': Mem, a: bv64)
  requires Kept(h1, lo, len, m, m') && StackR(h1, a) && StackR(h1, a + 7)
  requires len <= a - lo && a - lo <= 0x1_0000
  ensures Load(m', a, 8) == Load(m, a, 8)
{ reveal Kept(); reveal StackR(); reveal InR(); }

// a doubleword at r1 + k of a frame lies in this thread's stack
lemma FrameR(h1: bv64, r1: bv64, k: bv64)
  requires ValidH1(h1) && 0x300 <= r1 - h1 && k <= 0xf8 && r1 - h1 <= 0x1ef8 - k
  ensures StackR(h1, RealAddr(r1 + k)) && StackR(h1, RealAddr(r1 + k) + 7)
{ }

// the same for a doubleword at r1 + k of the caller's frame, the callee's hole [r1 - d, + len)
// just below r1: the RealAddr arithmetic done here, once, for the generated VCs (KPage)
lemma CallLoadKeptF(h1: bv64, r1: bv64, d: bv64, len: bv64, k: bv64, m: Mem, m': Mem)
  requires ValidH1(h1) && 0x300 <= r1 - h1 && len <= d && d <= 0x100 && k <= 0xf8 && r1 - h1 <= 0x1ef8 - k
  requires Kept(h1, RealAddr(r1 - d), len, m, m')
  ensures Load(m', RealAddr(r1 + k), 8) == Load(m, RealAddr(r1 + k), 8)
  ensures StackR(h1, RealAddr(r1 + k)) && StackR(h1, RealAddr(r1 + k) + 7)
{
  assert RealAddr(r1 + k) == RealAddr(r1 - d) + d + k;
  CallLoadKept(h1, RealAddr(r1 - d), len, m, m', RealAddr(r1 + k));
}

// the doubleword at a = r1 + k of a frame across an environment step; only the load equality is
// stated (no StackR facts reach the generated VC), about RealAddr(a). Pass a as the expression
// r1 + K: a literal argument K is spelled Lit(K) in Boogie, unlike the generated code, and equating
// the two takes a quantifier round that floods the routine's StackKeepX instances.
lemma FrameLoadEnv(h1: bv64, r1: bv64, k: bv64, a: bv64, m: Mem, m': Mem)
  requires ValidH1(h1) && 0x300 <= r1 - h1 && k <= 0xf8 && r1 - h1 <= 0x1ef8 - k && a == r1 + k
  requires StackKeepX(h1, 0, 0, m, m')
  ensures Load(m', RealAddr(a), 8) == Load(m, RealAddr(a), 8)
{ FrameR(h1, r1, k); StackLoadKept(h1, m, m', RealAddr(r1 + k), 8); }
// the same across a call (the callee's hole [r1 - d, + len) below r1) and the step after it
lemma CallEnvLoadKept(h1: bv64, r1: bv64, d: bv64, len: bv64, k: bv64, a: bv64, m: Mem, m': Mem, m'': Mem)
  requires ValidH1(h1) && 0x300 <= r1 - h1 && len <= d && d <= 0x100 && k <= 0xf8 && r1 - h1 <= 0x1ef8 - k
  requires a == r1 + k && Kept(h1, RealAddr(r1 - d), len, m, m') && StackKeepX(h1, 0, 0, m', m'')
  ensures Load(m'', RealAddr(a), 8) == Load(m, RealAddr(a), 8)
{ CallLoadKeptF(h1, r1, d, len, k, m, m'); FrameLoadEnv(h1, r1, k, a, m', m''); }

lemma StackLoadKept(h1: bv64, m: Mem, m': Mem, a: bv64, sz: nat)
  requires sz == 4 || sz == 8
  requires StackKeepX(h1, 0, 0, m, m') && StackR(h1, a) && StackR(h1, a + (sz as bv64) - 1)
  ensures Load(m', a, sz) == Load(m, a, sz)
{ reveal StackR(); reveal InR(); }

lemma KeptZero(h1: bv64, pc: bv64, own: bv16, lo: bv64, len: bv64, m0: Mem, m: Mem, a: bv64, n: bv64)
  requires Kept(h1, lo, len, m0, m)
  requires StoreOK(h1, pc, own, lo, len, a, n)
  requires ValidH1(h1) && (J(m) && JR(m) && JS(m) && JT(m))
  ensures Kept(h1, lo, len, m0, Zero(m, a, n)) && (J(Zero(m, a, n)) && JR(Zero(m, a, n)) && JS(Zero(m, a, n)) && JT(Zero(m, a, n)))
  ensures TKeep(own, m, Zero(m, a, n))
{
  ZeroInv(h1, pc, own, lo, len, m, a, n);
  reveal Kept(); reveal StoreOK();
  var m' := Zero(m, a, n);
  forall b | Stable(b) || Boot(b) || (StackR(h1, b) && len <= b - lo) ensures Rd8(m', b) == Rd8(m0, b) {
    assert !InHole(h1, lo, len, b);
  }
}

// rangeFree h1 d n (Spec.lean)
// opaque: only the RangeStore lemmas below look inside
opaque predicate RangeFree(h1: bv64, d: bv64, n: bv64) {
  var lo := RealAddr(d);
  var base := (h1 | 0x100_0000_0000) + 0x200;
  n == 0 ||
  (d >> 63 == (d + n - 1) >> 63 && (d & 0x3ff_ffff_ffff) + n <= 0x400_0000_0000 &&
   ((lo + n <= 0x100_0000_0000) ||
    (lo >> 40 == 3 && (lo & 0xff_ffff_ffff) + n <= 0x100_0000_0000) ||
    (lo >> 16 == 0x162_001b && (lo & 0xffff) + n <= 0x1_0000) ||
    (lo - base < 0x1d00 && lo - base + n <= 0x1d00)))
}

// free memory off this thread's stack, as a real-mode address (bit 63 set: a kernel buffer as KBuf
// or 0x2a18 return it) and at most 4 GB long: any RangeFree case but the stack window
predicate KFree(h1: bv64, d: bv64, n: bv64) {
  n == 0 || (d >> 63 == 1 && n <= 0x1_0000_0000 && RangeFree(h1, d, n) && !InStack(h1, RealAddr(d)))
}
lemma RealAddrAdd(d: bv64, n: bv64, k: bv64)
  requires d >> 63 == 1 && n <= 0x1_0000_0000 && d >> 63 == (d + n - 1) >> 63 && (d & 0x3ff_ffff_ffff) + n <= 0x400_0000_0000 && k < n
  ensures RealAddr(d + k) == RealAddr(d) + k && (d + k) >> 63 == 1
{
  assert (d & 0x3ff_ffff_ffff) + k < 0x400_0000_0000;
  assert (d + k) & 0x3ff_ffff_ffff == (d & 0x3ff_ffff_ffff) + k;
}
// an entry's address as 0x57c computes it is a PTE cell (an EA below 2^63: RealAddr adds bit 40)
lemma PteAt(r: bv64)
  requires r & !0x7ffc == 0x68_01f5_0000
  ensures InR(RealAddr(r), 0x168_01f5_0000, 0x168_01f5_7ffd) && PteAddr(RealAddr(r))
{}
// a PTE cell is kept across an environment step while the paging lock 0x6920 is held (the PTE
// rely of OwnedR)
lemma PteKept(h1: bv64, own: bv16, m: Mem, m': Mem, r: bv64)
  requires own & 0x80 != 0 && r & !0x7ffc == 0x68_01f5_0000 && Rely(h1, own, m, m')
  ensures Load(m', RealAddr(r), 4) == Load(m, RealAddr(r), 4)
{
  PteAt(r);
  RelyLoadKept(h1, own, m, m', RealAddr(r));
}
// an entry J allows, as a 32-bit word (0x29838's result: its sel, w and page from a PTE)
predicate VOK(v: bv64) { v <= 0xffff_ffff && Jpte(v as bv32) }
// the page of a valid such entry, and an offset range inside it, is free memory off the stack
// (0x2afe0's result: RA[41:16] = v[31:6], bit 63 set)
lemma PteKFree(h1: bv64, v: bv64, a: bv64, n: bv64)
  requires ValidH1(h1) && VOK(v) && v & 8 != 0 && n <= 0x1_0000 && (a & 0xffff) + n <= 0x1_0000
  ensures KFree(h1, ((((v << 10) | (v >> 54)) & 0x3ff_ffff_ffff) & 0xffff_ffff_ffff_0000) | 0x8000_0000_0000_0000 | (a & 0xffff), n)
{
  reveal RangeFree();
  var d := ((((v << 10) | (v >> 54)) & 0x3ff_ffff_ffff) & 0xffff_ffff_ffff_0000) | 0x8000_0000_0000_0000 | (a & 0xffff);
  assert RealAddr(d) == ((v << 10) & 0x3ff_ffff_0000) | (a & 0xffff);
}
// a kernel buffer as KBuf (0x29d8) and 0x2a18 check and return it: [a, a + n) inside
// [0x4_0000, 0x2000_0000) as 32-bit values, tagged with bit 63
lemma KBufKFree(h1: bv64, a: bv64, n: bv64)
  requires ValidH1(h1) && ((a & 0xffff_ffff) - 0x4_0000) & 0xffff_ffff <= 0x1ffb_ffff
  requires n <= 0xffff_ffff && n <= (0x2000_0000 - a) & 0xffff_ffff
  ensures KFree(h1, (a & 0xffff_ffff) | 0x8000_0000_0000_0000, n)
{
  reveal RangeFree();
  var d := (a & 0xffff_ffff) | 0x8000_0000_0000_0000;
  assert RealAddr(d) == a & 0xffff_ffff;
}
// a prefix and the rest of such a range are such ranges (a loop over its blocks)
lemma {:isolate_assertions} KFreeSplit(h1: bv64, d: bv64, n: bv64, k: bv64)
  requires ValidH1(h1) && KFree(h1, d, n) && k <= n
  ensures KFree(h1, d, k) && KFree(h1, d + k, n - k)
{
  reveal RangeFree();
  if k != 0 && k != n {
    RealAddrAdd(d, n, k);
    RealAddrAdd(d, n, n - 1);
  }
}

// the four bytes of an aligned lock word are lock-word bytes
lemma LockWordBytes(a: bv64)
  requires LockWord(a) && a & 3 == 0
  ensures forall b: bv64 :: b - a < 4 ==> LockWord(b)
{}
// real-address translation keeps the low 12 bits
lemma RealAddrLow(ea: bv64) ensures RealAddr(ea) & 0xfff == ea & 0xfff {}

// a call by contract: the callee keeps memory outside its hole [lo2, lo2 + len2), which lies in ours
lemma KeptCall(h1: bv64, lo: bv64, len: bv64, lo2: bv64, len2: bv64, m0: Mem, m1: Mem, m2: Mem)
  requires Kept(h1, lo, len, m0, m1) && Kept(h1, lo2, len2, m1, m2)
  requires forall a: bv64 :: StackR(h1, a) && a - lo2 < len2 ==> a - lo < len
  ensures Kept(h1, lo, len, m0, m2)
{ reveal Kept(); }

// a callee's stack hole [RealAddr(x), n) inside the routine's [RealAddr(y), m), from EA arithmetic:
// both in the thread's 8 KB block, below 2^40, where RealAddr adds 2^40. Discharges KeptCall's
// quantified precondition once (pcvr emits it at stack-hole calls; doc/pcvr-design.md §16): left to
// Z3 at each call it was heavy-tailed (0x2d520 at 0x2d570: 1.6M for four seeds, 164M and 360M for two)
// HoleInStack's precondition, opaque: a caller proves it with `reveal`, which instantiates the
// arithmetic on the caller's own terms; the call then matches it by congruence. As plain requires,
// Z3 rebuilt the arithmetic over the call's argument variables and had to prove the new circuits
// equal to the caller's: 21-202M at 0x29968's copy, 0.3M this way (doc/pcvr-design.md §16)
opaque ghost predicate StackHoleOK(h1: bv64, x: bv64, n: bv64, y: bv64, m: bv64) {
  ValidH1(h1) && y - h1 < 0x2000 && m <= 0x2000 - (y - h1) && x - y <= m && n <= m - (x - y)
}
// the routine's hole [y, y + m) in its thread's stack block: the one goal pcvr's stack geometry
// rests on (emit.rs; GeomHole, GeomClear, GeomApart in lib/Lift.dfy)
predicate HoleInStk(h1: bv64, y: bv64, m: bv64) { ValidH1(h1) && y - h1 < 0x2000 && m <= 0x2000 - (y - h1) }
lemma HoleInStack(h1: bv64, x: bv64, n: bv64, y: bv64, m: bv64)
  requires StackHoleOK(h1, x, n, y, m)
  ensures HoleIn(h1, RealAddr(x), n, RealAddr(y), m)
{
  reveal StackHoleOK();
  reveal HoleIn();
  assert RealAddr(x) == x + 0x100_0000_0000;
  assert RealAddr(y) == y + 0x100_0000_0000;
}
// a callee's hole [lo2, lo2 + len2) inside the caller's [lo, lo + len), on the stack: KeptCall's
// containment as an opaque fact, so that a call's query matches it as a term (HoleInStack's
// ensures) and never instantiates the quantifier: as a quantifier it cost 193M at 0x29968's copy
// although HoleInStack stated it (doc/pcvr-design.md §16)
opaque ghost predicate HoleIn(h1: bv64, lo2: bv64, len2: bv64, lo: bv64, len: bv64) {
  forall a: bv64 :: StackR(h1, a) && a - lo2 < len2 ==> a - lo < len
}
// the containment proved directly, where HoleInStack does not apply (a hole off the stack)
lemma HoleInQ(h1: bv64, lo2: bv64, len2: bv64, lo: bv64, len: bv64)
  requires forall a: bv64 :: StackR(h1, a) && a - lo2 < len2 ==> a - lo < len
  ensures HoleIn(h1, lo2, len2, lo, len)
{ reveal HoleIn(); }

// ---- a contract with two holes (`hole2`, doc/pcvr-design.md §11): an assumed callee that writes
// its stack and one more range, e.g. a block cipher's output in its caller's frame ----
opaque ghost predicate Kept2(h1: bv64, lo: bv64, len: bv64, lo2: bv64, len2: bv64, m0: Mem, m: Mem) {
  (forall a {:trigger Rd8(m, a)} :: Stable(a) || Boot(a) ==> Rd8(m, a) == Rd8(m0, a)) &&
  (forall a {:trigger Rd8(m, a)} :: StackR(h1, a) && len <= a - lo && len2 <= a - lo2 ==> Rd8(m, a) == Rd8(m0, a))
}
ghost predicate MemPost2(h1: bv64, lo: bv64, len: bv64, lo2: bv64, len2: bv64, m0: Mem, m: Mem) {
  Kept2(h1, lo, len, lo2, len2, m0, m) && J(m) && JR(m) && JS(m) && JT(m)
}
ghost predicate StackKeepX2(h1: bv64, lo: bv64, len: bv64, lo2: bv64, len2: bv64, m: Mem, m': Mem) {
  forall a {:trigger Rd8(m', a)} :: StackR(h1, a) && len <= a - lo && len2 <= a - lo2 ==> Rd8(m', a) == Rd8(m, a)
}
lemma KeptStackX2(h1: bv64, lo: bv64, len: bv64, lo2: bv64, len2: bv64, m: Mem, m': Mem)
  requires Kept2(h1, lo, len, lo2, len2, m, m') ensures StackKeepX2(h1, lo, len, lo2, len2, m, m')
{ reveal Kept2(); }
// a call by a two-hole contract: both holes' stack bytes lie in ours
lemma KeptCallH(h1: bv64, lo: bv64, len: bv64, lo2: bv64, len2: bv64, m0: Mem, m1: Mem, m2: Mem)
  requires Kept(h1, lo, len, m0, m1) && Kept(h1, lo2, len2, m1, m2)
  requires HoleIn(h1, lo2, len2, lo, len)
  ensures Kept(h1, lo, len, m0, m2)
{ reveal HoleIn(); KeptCall(h1, lo, len, lo2, len2, m0, m1, m2); }
lemma KeptCall2H(h1: bv64, lo: bv64, len: bv64, lo2: bv64, len2: bv64, lo3: bv64, len3: bv64, m0: Mem, m1: Mem, m2: Mem)
  requires Kept(h1, lo, len, m0, m1) && Kept2(h1, lo2, len2, lo3, len3, m1, m2)
  requires HoleIn(h1, lo2, len2, lo, len) && HoleIn(h1, lo3, len3, lo, len)
  ensures Kept(h1, lo, len, m0, m2)
{ reveal HoleIn(); KeptCall2(h1, lo, len, lo2, len2, lo3, len3, m0, m1, m2); }
lemma KeptCall2(h1: bv64, lo: bv64, len: bv64, lo2: bv64, len2: bv64, lo3: bv64, len3: bv64, m0: Mem, m1: Mem, m2: Mem)
  requires Kept(h1, lo, len, m0, m1) && Kept2(h1, lo2, len2, lo3, len3, m1, m2)
  requires forall a: bv64 :: StackR(h1, a) && a - lo2 < len2 ==> a - lo < len
  requires forall a: bv64 :: StackR(h1, a) && a - lo3 < len3 ==> a - lo < len
  ensures Kept(h1, lo, len, m0, m2)
{ reveal Kept(); reveal Kept2(); }

// the boot facts (Spec.lean bootMem): the pointer at RA 0x102_0001_62d0 is 0x64_01f1_8000; the
// key table's pointer at RA 0x102_0001_6660 is B + 0xfc00 (0x309d8-0x309e4, B from 0x270); the key
// area's at RA 0x102_0001_63c0 is B (0x3fc0), at RA 0x102_0001_6630 is B + 0xfd80 (0x3fe8) and at
// RA 0x102_0001_6628 is B + 0xf800 (0x3fd8: the security settings S, FINDINGS D15) and at RA
// 0x102_0001_6398 is B + 0x4000 (0x3fc8: the Ex vault V, FINDINGS D13)
ghost predicate BootFacts(m: Mem) {
  Load(m, 0x102_0001_62d0, 8) == 0x64_01f1_8000 && Load(m, 0x102_0001_6660, 8) == 0x76_01ee_fc00 &&
  Load(m, 0x102_0001_63c0, 8) == 0x76_01ee_0000 && Load(m, 0x102_0001_6630, 8) == 0x76_01ee_fd80 &&
  Load(m, 0x102_0001_6628, 8) == 0x76_01ee_f800 && Load(m, 0x102_0001_6398, 8) == 0x76_01ee_4000 &&
  Load(m, 0x102_0001_6328, 8) == 0x76_01ee_8000 &&
  Load(m, 0x102_0001_6300, 8) == 0x8000_0300_01ef_0000 && Load(m, 0x102_0001_6308, 8) == 0x8000_0300_01ef_0150 &&
  Load(m, 0x102_0001_6310, 4) == 0x2_0000 &&
  Load(m, 0x102_0001_6340, 8) == 0x64_01f1_0000 && Load(m, 0x102_0001_6348, 8) == 0x64_01f1_0150 &&
  Load(m, 0x102_0001_6350, 4) == 0x8000 &&
  Load(m, 0x102_0001_62d8, 8) == 0x76_01ee_fe00 && Load(m, 0x102_0001_6320, 8) == 0x64_01f1_8000 &&
  Load(m, 0x102_0001_62e0, 8) == 0x64_01f1_c000
}
lemma BootKept(h1: bv64, lo: bv64, len: bv64, m0: Mem, m: Mem)
  requires Kept(h1, lo, len, m0, m) && BootFacts(m0)
  ensures BootFacts(m)
{ reveal Kept(); }

// ---- stores inside a routine's argument range [d, d + n) (rangeFree, Spec.lean) ----
// the four regions of RangeFree, by the real address lo of d
predicate RegRaw(lo: bv64, n: bv64) { lo + n <= 0x100_0000_0000 }
predicate RegCrypt(lo: bv64, n: bv64) { lo >> 40 == 3 && (lo & 0xff_ffff_ffff) + n <= 0x100_0000_0000 }
predicate RegS(lo: bv64, n: bv64) { lo >> 16 == 0x162_001b && (lo & 0xffff) + n <= 0x1_0000 }
predicate RegStack(h1: bv64, lo: bv64, n: bv64) {
  var base := (h1 | 0x100_0000_0000) + 0x200; lo - base < 0x1d00 && lo - base + n <= 0x1d00
}
lemma RangeContig(h1: bv64, d: bv64, n: bv64, ea: bv64)
  requires ValidH1(h1) && RangeFree(h1, d, n) && n < 0x1_0000_0000 && ea - d < n
  ensures RealAddr(ea) == RealAddr(d) + (ea - d)
{
  reveal RangeFree();
  var lo := RealAddr(d);
  if d >> 63 == 1 { assert ea >> 63 == 1; }
  else {
    assert ea >> 63 == 0;
    assert !RegRaw(lo, n);
    if RegCrypt(lo, n) {} else if RegS(lo, n) {} else { assert RegStack(h1, lo, n); }
  }
}
lemma RangeByte(h1: bv64, d: bv64, n: bv64, j: bv64, pc: bv64, own: bv16)
  requires ValidH1(h1) && RangeFree(h1, d, n) && n < 0x1_0000_0000 && j < n
  ensures InHole(h1, RealAddr(d), n, RealAddr(d) + j) && StoreT(h1, pc, own, RealAddr(d) + j)
{
  reveal RangeFree();
  var lo := RealAddr(d); var b := lo + j;
  if RegRaw(lo, n) { assert b >> 40 == 0; }
  else if RegCrypt(lo, n) { assert b >> 40 == 3; }
  else if RegS(lo, n) { assert b >> 16 == 0x162_001b; }
  else { assert RegStack(h1, lo, n); assert InStack(h1, b); }
}
lemma AddLt(a: bv64, c: bv64, n: bv64, sz: bv64)
  requires a < n && c < sz && sz <= n - a ensures a + c < n {}
lemma {:isolate_assertions} RangeStoreFree(h1: bv64, d: bv64, n: bv64, ea: bv64, sz: bv64, pc: bv64, own: bv16)
  requires ValidH1(h1) && RangeFree(h1, d, n) && n < 0x1_0000_0000 && ea - d < n && sz <= n - (ea - d)
  ensures StoreOK(h1, pc, own, RealAddr(d), n, RealAddr(ea), sz)
{
  reveal StoreOK();
  RangeContig(h1, d, n, ea);
  var lo := RealAddr(d); var x := RealAddr(ea);
  assert x == lo + (ea - d);
  forall b: bv64 | b - x < sz
    ensures InHole(h1, lo, n, b) && StoreT(h1, pc, own, b)
  {
    var j := (ea - d) + (b - x);
    AddLt(ea - d, b - x, n, sz);
    assert lo + j == b;
    RangeByte(h1, d, n, j, pc, own);
  }
}
// a range a callee may store to (`writes D, N`): free memory, or cells this thread owns
predicate RangeOwnedE(own: bv16, d: bv64, n: bv64) {
  d <= 0x100_0000_0000 && n <= 0x100_0000_0000 - d && OwnedRange(own, RealAddr(d), n)
}
predicate RangeOK(h1: bv64, own: bv16, d: bv64, n: bv64) { RangeFree(h1, d, n) || RangeOwnedE(own, d, n) || HViewOwned(own, d, n) }
// a crypted view of a kernel buffer (0x3280): EA bits 63:40 = 0x80_0003 (HRMOR bypass, selector 3),
// bits 39:30 the whitening, bits 29:0 the physical address, the n bytes from it below 0x2000_0000
predicate CView(d: bv64, n: bv64) { d >> 40 == 0x80_0003 && n <= 0x2000_0000 && (d & 0x3fff_ffff) + n <= 0x2000_0000 }
// every sub-range of a crypted view may be written by an assumed routine
lemma CViewBuf(h1: bv64, own: bv16, d: bv64, n: bv64, k: bv64, m: bv64)
  requires CView(d, n) && k <= n && m <= n - k
  ensures BufOK(h1, own, d + k, m)
{ reveal RangeFree(); }
// a 4-byte load's upper word is 0 (in a large method Z3 does not unfold Load to see it: 0x36)
lemma Load4Low(m: Mem, a: bv64) ensures Load(m, a, 4) & 0xffff_ffff == Load(m, a, 4) {}
// a sub-range [k, k + m) of a stage [a, a + l) of a crypted view (0x36's bootloader stages): the
// bounds as the stage's checks give them, the no-wrap reasoning done here once
lemma CViewIn(h1: bv64, own: bv16, d: bv64, n: bv64, a: bv64, l: bv64, k: bv64, m: bv64)
  requires CView(d, n) && n <= 0x80_0000 && a <= n && l <= n - a && k <= l && m <= l - k
  ensures BufOK(h1, own, d + a + k, m)
{
  StageBound(n, a, l, k, m);
  CViewBuf(h1, own, d, n, a + k, m);
}
lemma StageBound(n: bv64, a: bv64, l: bv64, k: bv64, m: bv64)
  requires n <= 0x80_0000 && a <= n && l <= n - a && k <= l && m <= l - k
  ensures a + k <= n && m <= n - (a + k)
{
  assert a + k <= n;
}
// the facts StageNext gives about the next stage, one opaque atom: a cut's invariant spelled as this
// atom is checked at the call by matching, where its six bit-vector facts each took up to 400M in
// 0x36's large pieces, after the lemma, by search (doc/pcvr-design.md §20); revealed where used
opaque predicate StageFacts(V: bv64, N: bv64, p: bv64, len: bv64, next: bv64, left: bv64) {
  (p + 0x20) - V <= N && len - 0x20 <= N - ((p + 0x20) - V) && next == (p + 0x20) - V + (len - 0x20)
  && next <= N && left == N - next && 0x3c0 <= len - 0x20
}
// StageFacts' six facts, where a cut's method needs them (a reveal in a hint is scoped to the hint)
lemma UnpackStage(V: bv64, N: bv64, p: bv64, len: bv64, next: bv64, left: bv64)
  requires StageFacts(V, N, p, len, next, left)
  ensures (p + 0x20) - V <= N && len - 0x20 <= N - ((p + 0x20) - V)
  ensures next == (p + 0x20) - V + (len - 0x20) && next <= N && left == N - next
  ensures 0x3c0 <= len - 0x20
{
  reveal StageFacts();
}
// a stage's successor (0x36): from the stage at a (p = V + a) of length len, its checks 0x3e0 <= len
// <= l with l the bytes left, the next cursor values as the code computes them (len + a, l - len)
lemma {:isolate_assertions} StageNext(V: bv64, N: bv64, p: bv64, a: bv64, l: bv64, len: bv64)
  requires N <= 0x80_0000 && a <= N && l == N - a && 0x3e0 <= len && len <= l && p == V + a
  ensures StageFacts(V, N, p, len, len + a, l - len)
{
  var c := (p + 0x20) - V;
  assert c == a + 0x20;
  assert a + 0x20 <= N;
  assert len - 0x20 <= N - (a + 0x20);
  assert len + a == (a + 0x20) + (len - 0x20);
  assert len + a <= N;
  assert l - len == N - (len + a);
  reveal StageFacts();
}
// a bound carried to an equal term: Z3 rewrites `x == y` between sums (it cancels them), so `a <= x`
// does not follow from `a <= y` without bit-blasting; as a lemma's conclusion it is the goal's atom
// (0x36: 100M and more for each stage's bytes-left fact, doc/pcvr-design.md §20)
lemma LeEq(a: bv64, x: bv64, y: bv64) requires a <= y && x == y ensures a <= x {}
// a plain store into a crypted view (0x36 zeroes and patches the bootloaders in place): a view's
// bytes are real addresses 0x300_xxxx_xxxx (FreeStore), none Stable, Boot or on the stack
lemma CViewStore(h1: bv64, pc: bv64, own: bv16, d: bv64, n: bv64, ea: bv64, sz: bv64, lo: bv64, len: bv64)
  requires ValidH1(h1) && CView(d, n) && ea - d < n && sz <= n - (ea - d) && 1 <= sz <= 8
  ensures StoreOK(h1, pc, own, lo, len, RealAddr(ea), sz)
{
  reveal StoreOK();
  assert RealAddr(ea) == ea & 0x3ff_ffff_ffff && RealAddr(ea) >> 40 == 3;
  assert (RealAddr(ea) & 0xff_ffff_ffff) + sz <= 0x100_0000_0000;
  forall b: bv64 | b - RealAddr(ea) < sz ensures StoreT(h1, pc, own, b) && InHole(h1, lo, len, b) {
    assert b >> 40 == 3;
  }
}

// a sub-range of a range an assumed routine may write
lemma BufSub(h1: bv64, own: bv16, d: bv64, n: bv64, k: bv64, m: bv64)
  requires BufOK(h1, own, d, n) && n <= 0x1_0000 && k <= n && m <= n - k
  ensures BufOK(h1, own, d + k, m)
{
  // each case a lemma of its own, the predicates hidden here: in one query, with OwnedRange's
  // eight disjuncts, it took 384-430M (timed out in the corpus run of 2026-12-04)
  hide RangeOwnedE, RealAddr;
  if RangeOwnedE(own, d, n) {
    OwnedSub(own, d, n, k, m);
  } else if HViewOwned(own, d, n) {
    HViewSub(own, d, n, k, m);
  } else {
    FreeSub(h1, d, n, k, m);
  }
}
lemma OwnedSub(own: bv16, d: bv64, n: bv64, k: bv64, m: bv64)
  requires RangeOwnedE(own, d, n) && k <= n && m <= n - k
  ensures RangeOwnedE(own, d + k, m)
{
  assert RealAddr(d + k) == RealAddr(d) + k;
  OwnedRangeSub(own, RealAddr(d), n, k, m);
}
lemma FreeSub(h1: bv64, d: bv64, n: bv64, k: bv64, m: bv64)
  requires RangeFree(h1, d, n) && (RealAddr(d) + n <= 0x100_0000_0000 || RealAddr(d) >> 40 == 3)
  requires n <= 0x1_0000 && k <= n && m <= n - k
  ensures RangeFree(h1, d + k, m) && (RealAddr(d + k) + m <= 0x100_0000_0000 || RealAddr(d + k) >> 40 == 3)
{ reveal RangeFree(); }
// a sub-range of an owned range, one disjunct at a time
lemma OwnedRangeSub(o: bv16, lo: bv64, n: bv64, k: bv64, m: bv64)
  requires OwnedRange(o, lo, n) && k <= n && m <= n - k
  ensures OwnedRange(o, lo + k, m)
{}
// the word at a = r1 + k of a frame across an environment step (as FrameLoadEnv)
lemma FrameLoadEnv4(h1: bv64, r1: bv64, k: bv64, a: bv64, m: Mem, m': Mem)
  requires ValidH1(h1) && 0x300 <= r1 - h1 && k <= 0xf8 && r1 - h1 <= 0x1ef8 - k && a == r1 + k
  requires StackKeepX(h1, 0, 0, m, m')
  ensures Load(m', RealAddr(a), 4) == Load(m, RealAddr(a), 4)
{ FrameR(h1, r1, k); StackLoadKept(h1, m, m', RealAddr(r1 + k), 4); }

// the raw view (HRMOR bypass, selector 0) of a kernel buffer below 0x2000_0000 may be written by an
// assumed routine
// free memory below real address 2^40 is a BufOK range (the handlers' memcpy calls: in their
// VCs Z3 does not unfold BufOK by itself, 2026-12-03)
// a raw range (bit 63) low in the real address space, of any length below 2^32: free memory, the
// kernel's (A3); 0x75's table build encrypts up to 4 GB past the kernel's buffer (FINDINGS D25)
lemma RawBufW(h1: bv64, own: bv16, d: bv64, n: bv64)
  requires d >> 63 == 1 && d & 0x7fff_ffff_ffff_ffff < 0x2_0000_0000 && n <= 0x1_0000_0000
  ensures RangeFree(h1, d, n) && RealAddr(d) + n <= 0x100_0000_0000 && BufOK(h1, own, d, n)
{ reveal RangeFree(); }
lemma FreeBuf(h1: bv64, own: bv16, d: bv64, n: bv64)
  requires RangeFree(h1, d, n) && RealAddr(d) + n <= 0x100_0000_0000
  ensures BufOK(h1, own, d, n)
{}
// a range of the revocation list R + 4.. under its lock (0x48's memcpy and memset)
lemma RevBuf(h1: bv64, own: bv16, d: bv64, n: bv64)
  requires own & 0x8000 != 0 && 0x76_01ee_8004 <= d && d <= 0x76_01ee_be9c && n <= 0x76_01ee_be9c - d
  ensures BufOK(h1, own, d, n) && RangeOK(h1, own, d, n)
{ reveal RealAddr(); }
// a range of the revocation list D0 (S0's buffer: a crypted view, A3; SPEC §5.5)
lemma D0Buf(h1: bv64, own: bv16, d: bv64, n: bv64)
  requires 0x8000_0300_01ef_0000 <= d && d <= 0x8000_0300_01f1_0000 && n <= 0x8000_0300_01f1_0000 - d
  ensures BufOK(h1, own, d, n) && RangeOK(h1, own, d, n)
{ reveal RangeFree(); reveal RealAddr(); }
// a range of a crypted-view EA (selector 3) inside its 2^40 window may be written by an assumed
// routine (A3). The window bound is needed: KPage's views have random bits 39:30 (0x3300-0x330c)
lemma CryptBuf(h1: bv64, own: bv16, d: bv64, n: bv64)
  requires d >> 40 == 0x80_0003 && (d & 0xff_ffff_ffff) + n <= 0x100_0000_0000
  ensures BufOK(h1, own, d, n)
{ reveal RangeFree(); reveal RealAddr(); }
lemma RawBuf(h1: bv64, own: bv16, d: bv64, n: bv64, p: bv64)
  requires d == 0x8000_0000_0000_0000 | p && p <= 0x2000_0000 && n <= 0x2000_0000 - p
  ensures BufOK(h1, own, d, n)
{ reveal RangeFree(); }

// a range an assumed routine (A11) may write: free memory below real address 2^40 (never this
// thread's stack) or crypted (selector 3, never HV-private: SPEC A3), or cells of a held lock
predicate BufOK(h1: bv64, own: bv16, d: bv64, n: bv64) {
  (RangeFree(h1, d, n) && (RealAddr(d) + n <= 0x100_0000_0000 || RealAddr(d) >> 40 == 3)) || RangeOwnedE(own, d, n) ||
  HViewOwned(own, d, n)
}
// a range of a hashed view (HRMOR bypass, selector 1) as 0x33d8 forms it, in a window whose lock
// is held (HWinHeld): its cells are OwnedCell
opaque predicate HViewOwned(own: bv16, d: bv64, n: bv64) {
  d >> 40 == 0x80_0001 && HWinHeld(own, (d >> 32) & 0x3ff) &&
  0x4_0000 <= d & 0xffff_ffff && d & 0xffff_ffff <= 0x2000_0000 && n <= 0x2000_0000 - (d & 0xffff_ffff)
}
lemma HViewIntro(h1: bv64, own: bv16, d: bv64, n: bv64)
  requires d >> 40 == 0x80_0001 && HWinHeld(own, (d >> 32) & 0x3ff)
  requires 0x4_0000 <= d & 0xffff_ffff && d & 0xffff_ffff <= 0x2000_0000 && n <= 0x2000_0000 - (d & 0xffff_ffff)
  ensures HViewOwned(own, d, n) && BufOK(h1, own, d, n)
{ reveal HViewOwned(); }
lemma HViewBuf(h1: bv64, own: bv16, d: bv64, n: bv64)
  requires HViewOwned(own, d, n)
  ensures BufOK(h1, own, d, n) && RangeOK(h1, own, d, n)
  ensures 0x174_0004_0000 <= RealAddr(d) && RealAddr(d) + n <= 0x17d_0000_0000   // off every stack
{ reveal HViewOwned(); }
lemma HViewSub(own: bv16, d: bv64, n: bv64, k: bv64, m: bv64)
  requires HViewOwned(own, d, n) && k <= n && m <= n - k
  ensures HViewOwned(own, d + k, m)
{ reveal HViewOwned(); }
// a store into an owned hashed view
// (outside every stack, so for any lo, len)
lemma {:isolate_assertions} HViewStore(h1: bv64, d: bv64, n: bv64, ea: bv64, sz: bv64, pc: bv64, own: bv16, lo0: bv64, len: bv64)
  requires ValidH1(h1) && HViewOwned(own, d, n) && ea - d < n && sz <= n - (ea - d)
  ensures StoreOK(h1, pc, own, lo0, len, RealAddr(ea), sz)
  ensures 0x174_0000_0000 <= RealAddr(ea) && RealAddr(ea) + sz <= 0x17d_0000_0000   // off every stack
{
  reveal StoreOK(); reveal HViewOwned(); reveal OwnedWin();
  var lo := RealAddr(d); var x := RealAddr(ea);
  assert lo == d & 0x3ff_ffff_ffff;
  assert x == lo + (ea - d);
  forall b: bv64 | b - x < sz
    ensures InHole(h1, lo0, len, b) && StoreT(h1, pc, own, b)
  {
    var j := (ea - d) + (b - x);
    AddLt(ea - d, b - x, n, sz);
    assert b == lo + j;
    assert b >> 32 == lo >> 32;
    assert OwnedCell(own, b);
    assert !StackR(h1, b);
  }
}
lemma {:isolate_assertions} RangeStoreOwned(h1: bv64, d: bv64, n: bv64, ea: bv64, sz: bv64, pc: bv64, own: bv16)
  requires ValidH1(h1) && RangeOwnedE(own, d, n) && ea - d < n && sz <= n - (ea - d)
  ensures StoreOK(h1, pc, own, RealAddr(d), n, RealAddr(ea), sz)
{
  reveal StoreOK(); reveal OwnedSet();
  var lo := RealAddr(d); var x := RealAddr(ea);
  assert lo == d + 0x100_0000_0000;
  assert ea < 0x100_0000_0000;
  assert x == ea + 0x100_0000_0000;
  forall b: bv64 | b - x < sz
    ensures InHole(h1, lo, n, b) && StoreT(h1, pc, own, b)
  {
    var j := (ea - d) + (b - x);
    AddLt(ea - d, b - x, n, sz);
    assert b == lo + j;
    assert OwnedCell(own, b);
    assert !StackR(h1, b);
  }
}
lemma RangeStore(h1: bv64, d: bv64, n: bv64, ea: bv64, sz: bv64, pc: bv64, own: bv16)
  requires ValidH1(h1) && RangeOK(h1, own, d, n) && n < 0x1_0000_0000 && ea - d < n && sz <= n - (ea - d)
  ensures StoreOK(h1, pc, own, RealAddr(d), n, RealAddr(ea), sz)
{
  if RangeFree(h1, d, n) { RangeStoreFree(h1, d, n, ea, sz, pc, own); }
  else if RangeOwnedE(own, d, n) { RangeStoreOwned(h1, d, n, ea, sz, pc, own); }
  else { HViewStore(h1, d, n, ea, sz, pc, own, RealAddr(d), n); }
}

// the acquire's stwcx. (0x1bc) and the release's stw (0x1e8) to an aligned lock word: allowed,
// and outside every stack and constant range (no hole needed)
lemma LockStore(h1: bv64, pc: bv64, own: bv16, ea: bv64)
  requires ValidH1(h1) && LockWord(RealAddr(ea)) && ea & 3 == 0 && (pc == 0x1bc || pc == 0x1e8)
  ensures StoreOK(h1, pc, own, 0, 0, RealAddr(ea), 4)
{
  reveal StoreOK();
  RealAddrLow(ea);
  LockWordBytes(RealAddr(ea));
}

// a store inside a routine's stack frame [top - F, top) below its entry r1 = top
lemma FrameStore(h1: bv64, pc: bv64, own: bv16, top: bv64, F: bv64, ea: bv64, sz: bv64)
  requires ValidH1(h1) && F <= 0x1d00 && 0x200 + F <= top - h1 && top - h1 <= 0x1f00
  requires ea - (top - F) < F && sz <= F - (ea - (top - F))
  ensures StoreOK(h1, pc, own, RealAddr(top - F), F, RealAddr(ea), sz)
{
  reveal StoreOK();
  var base := h1 | 0x100_0000_0000;
  var j := ea - (top - F);
  assert RealAddr(top - F) == base + ((top - F) - h1);
  assert RealAddr(ea) == base + ((top - F) - h1) + j;
  forall b: bv64 | b - RealAddr(ea) < sz
    ensures StoreT(h1, pc, own, b) && InHole(h1, RealAddr(top - F), F, b)
  {
    var k := j + (b - RealAddr(ea));
    AddLt(j, b - RealAddr(ea), F, sz);
    assert b == RealAddr(top - F) + k;
    assert InStack(h1, b);
  }
}

// a store of the doubleword the lock 0x62c4 protects (Spec.lean ownedCell, bit 0x2), with the lock
// held: allowed, and outside every stack and constant range
lemma ProtFlagStore(h1: bv64, pc: bv64, own: bv16, lo: bv64, len: bv64, a: bv64)
  requires ValidH1(h1) && own & 2 != 0 && a == 0x164_01f1_8678
  ensures StoreOK(h1, pc, own, lo, len, a, 8)
{ reveal StoreOK(); }

// a store to the settings mirror in P (OwnedCell, bit 0x2) with 0x62c4 held
lemma MirrorStore(h1: bv64, pc: bv64, own: bv16, lo: bv64, len: bv64, a: bv64, n: bv64)
  requires ValidH1(h1) && own & 2 != 0 && 1 <= n <= 8
  requires (a == 0x164_01f1_8614 && n <= 4) || (0x164_01f1_8638 <= a && a <= 0x164_01f1_8650 - n)
  ensures StoreOK(h1, pc, own, lo, len, a, n)
{ reveal StoreOK(); }

// the stat counters' mirror P + 0x700 (0x80 bytes) is an interval of cells of 0x62c4
lemma MirrorRange(own: bv16)
  requires own & 2 != 0
  ensures RangeOwnedE(own, 0x64_01f1_8700, 0x80)
{ }

// a store to a cell of 0x62c4 (bit 0x2) with it held: 0x2e580's settings in P, its count r2 +
// 0x1_62c8 and its per-id counters B + 0xfe00 + id (OwnedCell)
lemma SetStore(h1: bv64, pc: bv64, own: bv16, lo: bv64, len: bv64, a: bv64, n: bv64)
  requires ValidH1(h1) && own & 2 != 0 && 1 <= n <= 8
  requires (0x164_01f1_8400 <= a && a <= 0x164_01f1_8600 - n) || (0x164_01f1_8678 <= a && a <= 0x164_01f1_8820 - n) ||
           (a == 0x102_0001_62c8 && n <= 4) || (0x176_01ee_fe00 <= a && a <= 0x176_01ee_fe21 - n)
  ensures StoreOK(h1, pc, own, lo, len, a, n)
{ reveal StoreOK(); reveal OwnedSet(); }
// a store to P's id table [P, P + 0x400) with 0x62f8 (bit 0x4) held
lemma IdStore(h1: bv64, pc: bv64, own: bv16, lo: bv64, len: bv64, a: bv64, n: bv64)
  requires ValidH1(h1) && own & 4 != 0 && 1 <= n <= 8 && 0x164_01f1_8000 <= a && a <= 0x164_01f1_8400 - n
  ensures StoreOK(h1, pc, own, lo, len, a, n)
{ reveal StoreOK(); reveal OwnedSet(); }
// the settings of 0x2e580 in P are intervals of cells of 0x62c4, P's id table of 0x62f8
lemma SetRange(own: bv16, d: bv64, n: bv64)
  requires own & 2 != 0
  requires (0x64_01f1_8400 <= d && d <= 0x64_01f1_8600 && n <= 0x64_01f1_8600 - d) ||
           (0x64_01f1_8780 <= d && d <= 0x64_01f1_8820 && n <= 0x64_01f1_8820 - d)
  ensures RangeOwnedE(own, d, n)
{ }
lemma IdRange(own: bv16, d: bv64, n: bv64)
  requires own & 4 != 0 && 0x64_01f1_8000 <= d && d <= 0x64_01f1_8400 && n <= 0x64_01f1_8400 - d
  ensures RangeOwnedE(own, d, n)
{ }

lemma FlagStore(h1: bv64, pc: bv64, own: bv16, lo: bv64, len: bv64, a: bv64)
  requires ValidH1(h1) && own & 0x20 != 0 && (a == 0x100_0000_0030 || a == 0x164_01f1_8610)
  ensures StoreOK(h1, pc, own, lo, len, a, 4)
{ reveal StoreOK(); }

// the save slots of a handler's prologue (std r12,-8(r1); std r30,-0x18(r1); std r31,-0x10(r1))
ghost predicate Saved(h1: bv64, m: Mem, r1: bv64, lr: bv64, r30: bv64, r31: bv64) {
  Load(m, RealAddr(r1 - 8), 8) == lr && Load(m, RealAddr(r1 - 0x18), 8) == r30 &&
  Load(m, RealAddr(r1 - 0x10), 8) == r31
}
// one saved doubleword: the 8 bytes at EA a hold v
ghost predicate Slot(m: Mem, a: bv64, v: bv64) { Load(m, RealAddr(a), 8) == v }

// ---- interrupt vectors (doc/pcvr-design.md, Interrupt vectors): the refill handler 0x300 ----
// I1 (SPEC §4.1) for a TLB entry with real-page register rpn and virtual-page register vpn (Spec.lean I1tlb)
predicate I1tlb(rpn: bv64, vpn: bv64) {
  var sel := (rpn >> 40) & 3;
  var w := (rpn >> 32) & 0xff;
  var page := (rpn >> 16) & 0xffff;
  var large := (vpn >> 2) & 1 == 1;
  var lp := (rpn >> 12) & 1;
  var at64K := !large || lp == 0;
  rpn >> 42 == 0 &&
    (sel == 0 || sel == 3 || (sel == 1 && InK(w, page) && at64K) || (rpn >> 16 == 0x200_0005 && at64K))
}
// G1 at an rfid (Spec.lean ExitOK): SRR0/SRR1 still those of the interrupt, or SRR1[HV] = 0
predicate ExitOK(srr0_0: bv64, srr1_0: bv64, srr0: bv64, srr1: bv64) {
  (srr0 == srr0_0 && srr1 & !0x0200_2000 == srr1_0 & !0x0200_2000) || (srr1 >> 60) & 1 == 0
}
// hv.rely (Spec.lean rely): the others keep the stable and boot ranges, and J, JR
opaque ghost predicate RelyV(m: Mem, m': Mem) {
  forall a {:trigger Rd8(m', a)} :: Stable(a) || Boot(a) ==> Rd8(m', a) == Rd8(m, a)
}
method {:axiom} EnvV(m: Mem) returns (m': Mem)
  requires (J(m) && JR(m) && JS(m) && JT(m))
  ensures RelyV(m, m') && (J(m') && JR(m') && JS(m') && JT(m'))

// what a vector keeps of memory: the stable and boot ranges (Kept without the stack)
opaque ghost predicate KeptV(m0: Mem, m: Mem) {
  forall a {:trigger Rd8(m, a)} :: Stable(a) || Boot(a) ==> Rd8(m, a) == Rd8(m0, a)
}
ghost predicate MemPostV(m0: Mem, m: Mem) { KeptV(m0, m) && (J(m) && JR(m) && JS(m) && JT(m)) }
lemma KeptVRefl(m: Mem) ensures KeptV(m, m) { reveal KeptV(); }
lemma KeptVEnv(m0: Mem, m: Mem, m': Mem)
  requires KeptV(m0, m) && RelyV(m, m') ensures KeptV(m0, m')
{ reveal KeptV(); reveal RelyV(); }
lemma KeptVStore(h1: bv64, pc: bv64, own: bv16, m0: Mem, m: Mem, a: bv64, sz: nat, szb: bv64, v: bv64)
  requires (sz == 1 && szb == 1) || (sz == 2 && szb == 2) || (sz == 4 && szb == 4) || (sz == 8 && szb == 8)
  requires KeptV(m0, m) && StoreOK(h1, pc, own, 0, 0, a, szb)
  requires ValidH1(h1) && (J(m) && JR(m) && JS(m) && JT(m))
  ensures KeptV(m0, Store(m, a, sz, v)) && (J(Store(m, a, sz, v)) && JR(Store(m, a, sz, v)) && JS(Store(m, a, sz, v)) && JT(Store(m, a, sz, v)))
  ensures TKeep(own, m, Store(m, a, sz, v))
{
  StoreInv(h1, pc, own, 0, 0, m, a, sz, szb, v);
  reveal KeptV(); reveal StoreOK(); reveal Store();
  var m' := Store(m, a, sz, v);
  forall b | Stable(b) || Boot(b) ensures Rd8(m', b) == Rd8(m0, b) {
    assert !InHole(h1, 0, 0, b);
    assert b - a >= szb;
  }
}
lemma KeptVZero(h1: bv64, pc: bv64, own: bv16, m0: Mem, m: Mem, a: bv64, n: bv64)
  requires KeptV(m0, m) && StoreOK(h1, pc, own, 0, 0, a, n)
  requires ValidH1(h1) && (J(m) && JR(m) && JS(m) && JT(m))
  ensures KeptV(m0, Zero(m, a, n)) && (J(Zero(m, a, n)) && JR(Zero(m, a, n)) && JS(Zero(m, a, n)) && JT(Zero(m, a, n)))
  ensures TKeep(own, m, Zero(m, a, n))
{
  ZeroInv(h1, pc, own, 0, 0, m, a, n);
  reveal KeptV(); reveal StoreOK();
  forall b | Stable(b) || Boot(b) ensures Rd8(Zero(m, a, n), b) == Rd8(m0, b) {
    assert !InHole(h1, 0, 0, b);
  }
}

// the image on the bytes read: the kernel-mode dispatch table at RA 0x100_0000_08c0 (sixteen u16
// handler addresses, hv.bin 0x8c0; Spec.lean imageMem on constRanges)
ghost predicate Image(m: Mem) {
  Load(m, 0x100_0000_08c0, 2) == 0x1070 && Load(m, 0x100_0000_08c2, 2) == 0x1070 &&
  Load(m, 0x100_0000_08c4, 2) == 0x1070 && Load(m, 0x100_0000_08c6, 2) == 0x1070 &&
  Load(m, 0x100_0000_08c8, 2) == 0x1248 && Load(m, 0x100_0000_08ca, 2) == 0x1248 &&
  Load(m, 0x100_0000_08cc, 2) == 0x1248 && Load(m, 0x100_0000_08ce, 2) == 0x1248 &&
  Load(m, 0x100_0000_08d0, 2) == 0x12bc && Load(m, 0x100_0000_08d2, 2) == 0x10c4 &&
  Load(m, 0x100_0000_08d4, 2) == 0x12f0 && Load(m, 0x100_0000_08d6, 2) == 0x12f0 &&
  Load(m, 0x100_0000_08d8, 2) == 0x1338 && Load(m, 0x100_0000_08da, 2) == 0x1338 &&
  Load(m, 0x100_0000_08dc, 2) == 0x1124 && Load(m, 0x100_0000_08de, 2) == 0x1124
}
lemma KeptImage(m0: Mem, m: Mem)
  requires KeptV(m0, m) && Image(m0) ensures Image(m)
{ reveal KeptV(); }
// a table entry, for a symbolic index i < 16
lemma ImageEntry(m: Mem, i: bv64)
  requires Image(m) && i < 16
  ensures var t := Load(m, 0x100_0000_08c0 + 2 * i, 2);
    t == 0x1070 || t == 0x1248 || t == 0x12bc || t == 0x10c4 || t == 0x12f0 || t == 0x1338 || t == 0x1124
{
  if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else if i == 4 {} else if i == 5 {}
  else if i == 6 {} else if i == 7 {} else if i == 8 {} else if i == 9 {} else if i == 10 {}
  else if i == 11 {} else if i == 12 {} else if i == 13 {} else if i == 14 {} else {}
}
