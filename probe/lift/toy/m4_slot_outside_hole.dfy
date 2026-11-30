include "../../../lib/Lift.dfy"
// The lifted far shape, assertions only: six slots (r27-r31, LR) at r1_0 - 0x30 .. r1_0 - 8, frame 0x80.
ghost predicate Ctx(h1: bv64, r1_0: bv64, r2_0: bv64) {
  ValidH1(h1) && r2_0 == 0x2_0000_0000 && 0x280 <= r1_0 - h1 && r1_0 - h1 <= 0x1f00
}
predicate Out6(ra: bv64, n: bv64, r1_0: bv64) {
  Disj(ra, n, RealAddr(r1_0 - 0x30)) && Disj(ra, n, RealAddr(r1_0 - 0x28)) && Disj(ra, n, RealAddr(r1_0 - 0x20)) &&
  Disj(ra, n, RealAddr(r1_0 - 0x18)) && Disj(ra, n, RealAddr(r1_0 - 0x10)) && Disj(ra, n, RealAddr(r1_0 - 8))
}
predicate Miss6(lo: bv64, len: bv64, r1_0: bv64) {
  CallMiss(lo, len, RealAddr(r1_0 - 0x30)) && CallMiss(lo, len, RealAddr(r1_0 - 0x28)) && CallMiss(lo, len, RealAddr(r1_0 - 0x20)) &&
  CallMiss(lo, len, RealAddr(r1_0 - 0x18)) && CallMiss(lo, len, RealAddr(r1_0 - 0x10)) && CallMiss(lo, len, RealAddr(r1_0 - 8))
}
// the driver's entry obligations
method {:isolate_assertions} Entry(h1: bv64, r1_0: bv64, r2_0: bv64) requires Ctx(h1, r1_0, r2_0) {
  hide *; reveal Ctx, ValidH1, RealAddr, StackR, InR, Disj, SlotOK;
  var lo, len := RealAddr(r1_0 - 0x80), 0x80;
  var S0, S1, S2, S3, S4, S5 := RealAddr(r1_0 - 0x30), RealAddr(r1_0 - 0x28), RealAddr(r1_0 - 0x20), RealAddr(r1_0 - 0x18), RealAddr(r1_0 - 0x10), RealAddr(r1_0 + 8);
  assert SlotOK(h1, lo, len, S0); assert SlotOK(h1, lo, len, S1); assert SlotOK(h1, lo, len, S2);
  assert SlotOK(h1, lo, len, S3); assert SlotOK(h1, lo, len, S4); assert SlotOK(h1, lo, len, S5);
  assert Disj(S0, 8, S1); assert Disj(S1, 8, S2); assert Disj(S2, 8, S3); assert Disj(S3, 8, S4); assert Disj(S4, 8, S5);
}
// entry to the cut point: saves, stdu, a table load, a local store
method {:isolate_assertions} SegA(h1: bv64, r1_0: bv64, r2_0: bv64, r27_0: bv64, r28_0: bv64, r29_0: bv64, r30_0: bv64, r31_0: bv64, LR_0: bv64)
  returns (r1: bv64, s0: bv64, s1: bv64, s2: bv64, s3: bv64, s4: bv64, s5: bv64)
  requires Ctx(h1, r1_0, r2_0)
  ensures r1 == r1_0 - 0x80 && s0 == r27_0 && s1 == r28_0 && s2 == r29_0 && s3 == r30_0 && s4 == r31_0 && s5 == LR_0
{
  hide *; reveal Ctx, ValidH1, RealAddr, Disj, Out6;
  r1 := r1_0;
  { var ea := r1 - 0x30; assert ea == r1_0 - 0x30; s0 := r27_0; }
  { var ea := r1 - 0x28; assert ea == r1_0 - 0x28; s1 := r28_0; }
  { var ea := r1 - 0x20; assert ea == r1_0 - 0x20; s2 := r29_0; }
  { var ea := r1 - 0x18; assert ea == r1_0 - 0x18; s3 := r30_0; }
  { var ea := r1 - 0x10; assert ea == r1_0 - 0x10; s4 := r31_0; }
  { var ea := r1 - 8; assert ea == r1_0 - 8; s5 := LR_0; }
  { var ea := r1 - 0x80; assert Out6(RealAddr(ea), 8, r1_0); r1 := ea; }         // stdu r1,-0x80(r1)
  { var ea := r2_0 + 0x1_6e60; assert Out6(RealAddr(ea), 8, r1_0); }             // ld r9,0x16e60(r2)
  { var ea := r1 + 0x20; assert Out6(RealAddr(ea), 8, r1_0); }                   // std r9,0x20(r1)
  { var ea := r1 + 0x2c; assert Out6(RealAddr(ea), 4, r1_0); }                   // stw r3,0x2c(r1)
}
// cut point to the exit: a call that writes a local buffer, then the restores
method {:isolate_assertions} SegB(h1: bv64, r1_0: bv64, r2_0: bv64, r27_0: bv64, r28_0: bv64, r29_0: bv64, r30_0: bv64, r31_0: bv64, LR_0: bv64,
                                  r1: bv64, s0: bv64, s1: bv64, s2: bv64, s3: bv64, s4: bv64, s5: bv64)
  returns (r1': bv64, r27: bv64, r28: bv64, r29: bv64, r30: bv64, r31: bv64, LR: bv64)
  requires Ctx(h1, r1_0, r2_0)
  requires r1 == r1_0 - 0x80 && s0 == r27_0 && s1 == r28_0 && s2 == r29_0 && s3 == r30_0 && s4 == r31_0 && s5 == LR_0
  ensures r1' == r1_0 && r27 == r27_0 && r28 == r28_0 && r29 == r29_0 && r30 == r30_0 && r31 == r31_0 && LR == LR_0
{
  hide *; reveal Ctx, ValidH1, RealAddr, CallMiss, Miss6;
  { var c_lo, c_len := RealAddr(r1 + 0x10), 0x10; assert Miss6(c_lo, c_len, r1_0); }   // bl, callee writes [r1+0x10, +0x10)
  r1' := r1 + 0x80;
  { var ea := r1' - 0x30; assert ea == r1_0 - 0x30; r27 := s0; }
  { var ea := r1' - 0x28; assert ea == r1_0 - 0x28; r28 := s1; }
  { var ea := r1' - 0x20; assert ea == r1_0 - 0x20; r29 := s2; }
  { var ea := r1' - 0x18; assert ea == r1_0 - 0x18; r30 := s3; }
  { var ea := r1' - 0x10; assert ea == r1_0 - 0x10; r31 := s4; }
  { var ea := r1' - 8; assert ea == r1_0 - 8; LR := s5; }
}
