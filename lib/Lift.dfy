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
  // StoreT and InHole pass through: hidden, the byte's case is InHoleWiden. Unfolded in one query,
  // the lemma timed out in the corpus run of 2026-12-04 (470M); this way 0.1M plus InHoleWiden
  hide StoreT, InHole;
  forall b: bv64 | b - a < sz
    ensures StoreT(h1, pc, own, b) && InHole(h1, lo2, len2, b)
  {
    assert StoreT(h1, pc, own, b) && InHole(h1, lo, len, b);
    InHoleWiden(h1, lo, len, lo2, len2, b);
  }
}
lemma InHoleWiden(h1: bv64, lo: bv64, len: bv64, lo2: bv64, len2: bv64, b: bv64)
  requires InHole(h1, lo, len, b)
  requires len <= len2 && lo - lo2 <= len2 - len
  ensures InHole(h1, lo2, len2, b)
{
  // Stable, Boot and StackR pass through as propositions, and the arithmetic is a lemma of its
  // own: in this query, even after a split, Z3 bit-blasted it with the rest (72-206M by seed)
  hide Stable, Boot, StackR;
  if StackR(h1, b) {
    WidenArith(lo, len, lo2, len2, b);
  }
}
lemma WidenArith(lo: bv64, len: bv64, lo2: bv64, len2: bv64, b: bv64)
  requires b - lo < len && len <= len2 && lo - lo2 <= len2 - len
  ensures b - lo2 < len2
{
  // named, with AddLt inside `by`: 20M; AddLt on the expressions 67-85M, no lemma 182M
  var d := lo - lo2; var x := b - lo;
  assert d + x < len2 by { AddLt(d, x, len2, len); }
  assert b - lo2 == d + x;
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

// ---- keep (doc/pcvr-design.md §15): a cell [a, a + sz) of the frame, a = r1 - k, keeps the value
// it has in kp, step by step. The address is an expression argument (§13: not Lit-wrapped).
predicate KeepOK(h1: bv64, r1: bv64, k: bv64, sz: bv64) {
  ValidH1(h1) && 0x200 <= r1 - h1 && r1 - h1 <= 0x1f00 && sz <= k && k <= (r1 - h1) - 0x200
}
lemma KeepR(h1: bv64, r1: bv64, k: bv64, a: bv64, sz: bv64)
  requires KeepOK(h1, r1, k, sz) && a == r1 - k && (sz == 4 || sz == 8)
  ensures StackR(h1, RealAddr(a)) && StackR(h1, RealAddr(a) + (sz - 1)) && RealAddr(a) <= RealAddr(a) + (sz - 1)
{ reveal RealAddr(); reveal ValidH1(); reveal StackR(); reveal InR(); }
// across an Env step (Env's StackKeepX: the whole stack)
lemma KeepEnv(h1: bv64, r1: bv64, k: bv64, a: bv64, sz: nat, szb: bv64, kp: Mem, m: Mem, m': Mem)
  requires (sz == 4 && szb == 4) || (sz == 8 && szb == 8)
  requires KeepOK(h1, r1, k, szb) && a == r1 - k
  requires StackKeepX(h1, 0, 0, m, m') && Load(m, RealAddr(a), sz) == Load(kp, RealAddr(a), sz)
  ensures Load(m', RealAddr(a), sz) == Load(kp, RealAddr(a), sz)
{ KeepR(h1, r1, k, a, szb); StackLoadKept(h1, m, m', RealAddr(a), sz); }
// across a call: the cell outside the callee's hole
lemma KeepCall(h1: bv64, r1: bv64, k: bv64, a: bv64, sz: nat, szb: bv64, lo: bv64, len: bv64, kp: Mem, m: Mem, m': Mem)
  requires (sz == 4 && szb == 4) || (sz == 8 && szb == 8)
  requires KeepOK(h1, r1, k, szb) && a == r1 - k && Clear(lo, len, RealAddr(a), szb)
  requires StackKeepX(h1, lo, len, m, m') && Load(m, RealAddr(a), sz) == Load(kp, RealAddr(a), sz)
  ensures Load(m', RealAddr(a), sz) == Load(kp, RealAddr(a), sz)
{
  KeepR(h1, r1, k, a, szb);
  var b := RealAddr(a);
  forall i: bv64 | i < szb ensures Rd8(m', b + i) == Rd8(m, b + i) {
    reveal StackR(); reveal InR();
    assert StackR(h1, b + i);
  }
  assert Rd8(m', b) == Rd8(m, b) && Rd8(m', b + 1) == Rd8(m, b + 1) && Rd8(m', b + 2) == Rd8(m, b + 2) && Rd8(m', b + 3) == Rd8(m, b + 3);
  if sz == 8 {
    assert Rd8(m', b + 4) == Rd8(m, b + 4) && Rd8(m', b + 5) == Rd8(m, b + 5) && Rd8(m', b + 6) == Rd8(m, b + 6) && Rd8(m', b + 7) == Rd8(m, b + 7);
  }
}
lemma KeepCall2(h1: bv64, r1: bv64, k: bv64, a: bv64, sz: nat, szb: bv64, lo: bv64, len: bv64, lo2: bv64, len2: bv64, kp: Mem, m: Mem, m': Mem)
  requires (sz == 4 && szb == 4) || (sz == 8 && szb == 8)
  requires KeepOK(h1, r1, k, szb) && a == r1 - k && Clear(lo, len, RealAddr(a), szb) && Clear(lo2, len2, RealAddr(a), szb)
  requires StackKeepX2(h1, lo, len, lo2, len2, m, m') && Load(m, RealAddr(a), sz) == Load(kp, RealAddr(a), sz)
  ensures Load(m', RealAddr(a), sz) == Load(kp, RealAddr(a), sz)
{
  KeepR(h1, r1, k, a, szb);
  var b := RealAddr(a);
  forall i: bv64 | i < szb ensures Rd8(m', b + i) == Rd8(m, b + i) {
    reveal StackR(); reveal InR();
    assert StackR(h1, b + i);
  }
  assert Rd8(m', b) == Rd8(m, b) && Rd8(m', b + 1) == Rd8(m, b + 1) && Rd8(m', b + 2) == Rd8(m, b + 2) && Rd8(m', b + 3) == Rd8(m, b + 3);
  if sz == 8 {
    assert Rd8(m', b + 4) == Rd8(m, b + 4) && Rd8(m', b + 5) == Rd8(m, b + 5) && Rd8(m', b + 6) == Rd8(m, b + 6) && Rd8(m', b + 7) == Rd8(m, b + 7);
  }
}
// across a store of n bytes at ra apart from the cell (the routine's obligation)
lemma KeepStore(m: Mem, ra: bv64, n: nat, v: bv64, a: bv64, sz: nat, kp: Mem)
  requires (n == 1 || n == 2 || n == 4 || n == 8) && (sz == 4 || sz == 8)
  requires RealAddr(a) - ra >= n as bv64 && ra - RealAddr(a) >= sz as bv64
  requires Load(m, RealAddr(a), sz) == Load(kp, RealAddr(a), sz)
  ensures Load(Store(m, ra, n, v), RealAddr(a), sz) == Load(kp, RealAddr(a), sz)
{ StoreLoadFrame(m, ra, n, v); }
// across a zeroed line
lemma KeepZero(m: Mem, line: bv64, a: bv64, sz: nat, szb: bv64, kp: Mem)
  requires (sz == 4 && szb == 4) || (sz == 8 && szb == 8)
  requires RealAddr(a) - line >= 128 && line - RealAddr(a) >= szb
  requires Load(m, RealAddr(a), sz) == Load(kp, RealAddr(a), sz)
  ensures Load(Zero(m, line, 128), RealAddr(a), sz) == Load(kp, RealAddr(a), sz)
{
  var b := RealAddr(a);
  forall i: bv64 | i < szb ensures Rd8(Zero(m, line, 128), b + i) == Rd8(m, b + i) { }
  assert Rd8(Zero(m, line, 128), b) == Rd8(m, b) && Rd8(Zero(m, line, 128), b + 1) == Rd8(m, b + 1) && Rd8(Zero(m, line, 128), b + 2) == Rd8(m, b + 2) && Rd8(Zero(m, line, 128), b + 3) == Rd8(m, b + 3);
  if sz == 8 {
    assert Rd8(Zero(m, line, 128), b + 4) == Rd8(m, b + 4) && Rd8(Zero(m, line, 128), b + 5) == Rd8(m, b + 5) && Rd8(Zero(m, line, 128), b + 6) == Rd8(m, b + 6) && Rd8(Zero(m, line, 128), b + 7) == Rd8(m, b + 7);
  }
}

// The room for a copy of c bytes at offset k + (a - r) of a buffer: r of its a bytes are left
// (c <= r). Bounded sums, proved here once: in a routine's large query Z3 bit-blasted them (0x29968's
// copy into its caller's frame: up to 181M per goal; doc/pcvr-design.md §16).
lemma Room(k: bv64, a: bv64, r: bv64, c: bv64)
  requires k <= 0x1_0000 && a <= 0x1_0000 && r <= a && c <= r
  ensures k + (a - r) <= k + a && c <= (k + a) - (k + (a - r))
{}
lemma RoomIn(k: bv64, a: bv64, r: bv64, c: bv64, b: bv64)
  requires b <= 0x1_0000 && k <= b && a <= b - k && r <= a && c <= r
  ensures k + (a - r) <= b - c && c <= b
{}

// two ranges of this thread's stack page, [a, a + n) above [b, b + m): their real addresses are
// apart (a store into a caller's frame misses the callee's own frame: RevNonce)
lemma StackApart(h1: bv64, a: bv64, n: bv64, b: bv64, m: bv64)
  requires ValidH1(h1) && b - h1 <= 0x2000 && m <= 0x2000 - (b - h1) && a - h1 <= 0x2000 && n <= 0x2000 - (a - h1)
  requires 0 < m && b + m - h1 <= a - h1
  ensures Apart(RealAddr(a), n, RealAddr(b), m)
{
  assert a >> 40 == 0 && b >> 40 == 0;
  assert RealAddr(a) == a + 0x100_0000_0000 && RealAddr(b) == b + 0x100_0000_0000;
  assert a - b <= 0x2000 && m <= a - b;
}

// pcvr decides the stack geometry of a call from constant offsets (doc/pcvr-design.md, Stack
// geometry): sound by these lemmas. Y = r1_0 - H, the routine's hole [Y, Y + M) in the stack.
// a sub-range [x, x + n) of the hole (at offset x - y): the callee's hole is in ours
lemma GeomHole(h1: bv64, x: bv64, n: bv64, y: bv64, m: bv64)
  requires HoleInStk(h1, y, m) && x - y <= m && n <= m - (x - y)
  ensures HoleIn(h1, RealAddr(x), n, RealAddr(y), m)
{ reveal StackHoleOK(); HoleInStack(h1, x, n, y, m); }
// two sub-ranges of the hole, apart as effective addresses: apart as real addresses
lemma GeomClear(h1: bv64, x: bv64, n: bv64, s: bv64, k: bv64, y: bv64, m: bv64)
  requires HoleInStk(h1, y, m) && x - y <= m && n <= m - (x - y) && s - y <= m && k <= m - (s - y)
  requires Clear(x, n, s, k)
  ensures Clear(RealAddr(x), n, RealAddr(s), k)
{ reveal RealAddr(); reveal ValidH1(); }
lemma GeomApart(h1: bv64, q: bv64, n: bv64, s: bv64, k: bv64, y: bv64, m: bv64)
  requires HoleInStk(h1, y, m) && q - y <= m && n <= m - (q - y) && s - y <= m && k <= m - (s - y)
  requires Apart(q, n, s, k)
  ensures Apart(RealAddr(q), n, RealAddr(s), k)
{ reveal RealAddr(); reveal ValidH1(); }
// a callee with no hole (0, 0): its hole lies in ours and misses every slot (the empty range)
lemma GeomNone(h1: bv64, lo: bv64, len: bv64, x: bv64, m: bv64)
  requires 1 <= m <= 8
  ensures HoleIn(h1, 0, 0, lo, len) && Clear(0, 0, RealAddr(x), m)
{
  reveal HoleIn();
  assert RealAddr(x) <= 0x3ff_ffff_ffff by { reveal RealAddr(); }
}

// Two environment steps under the same `own` compose to one: Rely and StackKeepX are transitive
// (the reduction that drops Env after steps that touch only registers and the own stack).
lemma EnvMerge(h1: bv64, own: bv16, m0: Mem, m1: Mem, m2: Mem)
  requires Rely(h1, own, m0, m1) && Rely(h1, own, m1, m2)
  requires StackKeepX(h1, 0, 0, m0, m1) && StackKeepX(h1, 0, 0, m1, m2)
  ensures Rely(h1, own, m0, m2) && StackKeepX(h1, 0, 0, m0, m2)
{ reveal Rely(); reveal StackKeepX(); }
lemma EnvRefl(h1: bv64, own: bv16, m: Mem)
  ensures Rely(h1, own, m, m) && StackKeepX(h1, 0, 0, m, m)
{ reveal Rely(); reveal StackKeepX(); }
