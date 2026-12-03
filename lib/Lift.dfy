// Lifted stack slots (doc/pcvr-design.md): the obligations the translator emits, and (probe for now)
// the simulation lemmas showing they suffice, for two 8-byte slots s1, s2 (real addresses).
include "../platform/Hv.dfy"

// bytes [q, q + n) miss the slot [s, s + 8)
predicate Disj(q: bv64, n: bv64, s: bv64) { q - s >= 8 && s - q >= n }
// the slot [s, s + 8) misses a callee's hole [lo, lo + len), without wrapping
predicate CallMiss(lo: bv64, len: bv64, s: bv64) { len <= s - lo && s - lo <= 0xffff_ffff_ffff_fff8 }
// the entry obligation for one slot: on our stack, inside our hole [lo, lo + len), no wrap
predicate SlotOK(h1: bv64, lo: bv64, len: bv64, s: bv64) {
  StackR(h1, s) && StackR(h1, s + 7) && s < s + 7 && s - lo < len && s + 7 - lo < len
}

// ---- the forms pcvr emits (slot size m as a parameter)
// bytes [q, q + n) miss the slot [s, s + m)
predicate Apart(q: bv64, n: bv64, s: bv64, m: bv64) { q - s >= m && s - q >= n }
// the slot [s, s + m) misses a callee's hole [lo, lo + len), without wrapping
predicate Clear(lo: bv64, len: bv64, s: bv64, m: bv64) { len <= s - lo && s - lo <= 0 - m }
// the driver's entry obligation for one slot: on our stack, inside our hole, no wrap
predicate SlotIn(h1: bv64, lo: bv64, len: bv64, s: bv64, m: bv64) {
  StackR(h1, s) && StackR(h1, s + (m - 1)) && s <= s + (m - 1) && s - lo < len && s + (m - 1) - lo < len
}

// ---- A13 over the frame [top - F, top) below the entry r1 (`top`), the same preconditions as
// FrameStore. The translator checks the slots lie inside it and are disjoint, on constants.
predicate FrameOK(h1: bv64, top: bv64, F: bv64) {
  ValidH1(h1) && F <= 0x1000 && 0x200 + F <= top - h1 && top - h1 <= 0x1f00
}

// the Guar of a lifted slot store: the slot at offset j in the frame [top - F, top), j and sz
// constants (the translator checks the slot lies in the frame). FrameOK is matched as asserted at
// entry, so a routine's queries see no address arithmetic: the identity is proven here, once.
lemma SlotStore(h1: bv64, pc: bv64, own: bv16, top: bv64, F: bv64, j: bv64, sz: bv64)
  requires FrameOK(h1, top, F) && j < F && sz <= F - j
  ensures StoreOK(h1, pc, own, RealAddr(top - F), F, RealAddr(top - F + j), sz)
{
  FrameStore(h1, pc, own, top, F, top - F + j, sz);
}

// a store allowed with the hole [lo, lo + len) is allowed with any hole [lo2, lo2 + len2) that
// contains it (an unlifted frame store of an implementer: FrameStore's hole is the frame, FrameIn
// puts it in the contract's hole)
lemma StoreOKWiden(h1: bv64, pc: bv64, own: bv16, lo: bv64, len: bv64, lo2: bv64, len2: bv64, a: bv64, sz: bv64)
  requires StoreOK(h1, pc, own, lo, len, a, sz)
  requires len <= len2 && lo - lo2 <= len2 - len
  ensures StoreOK(h1, pc, own, lo2, len2, a, sz)
{
  reveal StoreOK();
  forall b: bv64 | b - a < sz
    ensures StoreT(h1, pc, own, b) && InHole(h1, lo2, len2, b)
  {
    assert InHole(h1, lo, len, b);
    if StackR(h1, b) {
      AddLt(lo - lo2, b - lo, len2, len);
      assert b - lo2 == (lo - lo2) + (b - lo);
    }
  }
}

// a lifted routine's frame [RealAddr(top - F), + F) lies in the hole [lo, lo + len) of the contract it
// implements (A16: the lifted slots lie in the hole)
predicate FrameIn(top: bv64, F: bv64, lo: bv64, len: bv64) {
  F <= len && RealAddr(top - F) - lo <= len - F
}

// a sub-range of a free range is free (a loop's step through a kernel buffer)
lemma RangeSub(h1: bv64, d: bv64, n: bv64, off: bv64, m: bv64)
  requires ValidH1(h1) && RangeFree(h1, d, n) && n < 0x1_0000_0000 && off <= n && m <= n - off
  ensures RangeFree(h1, d + off, m)
{
  reveal RangeFree();
  if m != 0 {
    RangeContig(h1, d, n, d + off);
    var lo := RealAddr(d); var e := d + off; var lo2 := RealAddr(e);
    assert lo2 == lo + off;
    assert A: e >> 63 == (e + m - 1) >> 63;
    assert B: (e & 0x3ff_ffff_ffff) + m <= 0x400_0000_0000;
    if RegRaw(lo, n) { assert RegRaw(lo2, m); }
    else if RegCrypt(lo, n) { assert RegCrypt(lo2, m); }
    else if RegS(lo, n) { assert RegS(lo2, m); }
    else { assert RegStack(h1, lo, n); assert RegStack(h1, lo2, m); }
  }
}

// a callee's hole [lo, lo + len) below a slot [s, s + m) of the thread's stack, both below r1
// (lo = r1 - klo, s = r1 - ks): the generated Clear obligation at a call. Pass lo and s as
// expressions (r1 + K, r1_0 - K), len and m as literals: the spelling of the generated code.
lemma HoleClear(h1: bv64, r1: bv64, lo: bv64, klo: bv64, len: bv64, s: bv64, ks: bv64, m: bv64)
  requires ValidH1(h1) && 0x300 <= r1 - h1 && r1 - h1 <= 0x1f00 && klo <= 0x100 && ks <= 0x100
  requires lo == r1 - klo && s == r1 - ks && 1 <= m && m <= ks && len <= klo && klo - len >= ks
  ensures Clear(RealAddr(lo), len, RealAddr(s), m)
{ reveal RealAddr(); assert RealAddr(lo) == RealAddr(r1) - klo && RealAddr(s) == RealAddr(r1) - ks; }
