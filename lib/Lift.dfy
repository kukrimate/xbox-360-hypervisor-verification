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

// a lifted routine's frame [RealAddr(top - F), + F) lies in the hole [lo, lo + len) of the contract it
// implements (A16: the lifted slots lie in the hole)
predicate FrameIn(top: bv64, F: bv64, lo: bv64, len: bv64) {
  F <= len && RealAddr(top - F) - lo <= len - F
}
