// The lifting argument of doc/pcvr-design.md, checked for two slots s1, s2: the real memory mr (slots
// in memory) and the lifted program's memory ma (slots as variables v1, v2) stay related by Rel
// across every kind of step, given only the assertions the translator emits.
include "../../lib/Lift.dfy"

predicate InS(a: bv64, s1: bv64, s2: bv64) { a - s1 < 8 || a - s2 < 8 }

// the entry obligations (asserted once by the driver)
predicate SlotsOK(h1: bv64, lo: bv64, len: bv64, s1: bv64, s2: bv64) {
  ValidH1(h1) && SlotOK(h1, lo, len, s1) && SlotOK(h1, lo, len, s2) && Disj(s1, 8, s2)
}

ghost predicate Rel(mr: Mem, ma: Mem, s1: bv64, s2: bv64, v1: bv64, v2: bv64) {
  (forall a {:trigger Rd8(mr, a)} {:trigger Rd8(ma, a)} :: !InS(a, s1, s2) ==> Rd8(mr, a) == Rd8(ma, a)) &&
  Load(mr, s1, 8) == v1 && Load(mr, s2, 8) == v2
}

// ---- facts about where slots can be (all bit-vector)
lemma InSStack(h1: bv64, lo: bv64, len: bv64, s1: bv64, s2: bv64, a: bv64)
  requires SlotsOK(h1, lo, len, s1, s2) && InS(a, s1, s2)
  ensures StackR(h1, a) && a - lo < len
  ensures !Stable(a) && !Boot(a) && !RootAddr(a)
  ensures forall k: bv64 :: k < 4 ==> !PteAddr(a - k)
  ensures forall k: bv64 :: k < 8 ==> !RootAddr(a - k)
{}

// ---- the witness for steps the environment or a callee takes: the real memory, with the lifted
// program's own bytes at the slots
function Copy8(m: Mem, src: Mem, s: bv64): Mem {
  Wr8(Wr8(Wr8(Wr8(Wr8(Wr8(Wr8(Wr8(m, s, Rd8(src, s)), s + 1, Rd8(src, s + 1)), s + 2, Rd8(src, s + 2)),
    s + 3, Rd8(src, s + 3)), s + 4, Rd8(src, s + 4)), s + 5, Rd8(src, s + 5)), s + 6, Rd8(src, s + 6)),
    s + 7, Rd8(src, s + 7))
}
function Patch(mr: Mem, ma: Mem, s1: bv64, s2: bv64): Mem { Copy8(Copy8(mr, ma, s1), ma, s2) }

lemma Copy8Rd(m: Mem, src: Mem, s: bv64, a: bv64)
  ensures Rd8(Copy8(m, src, s), a) == if a - s < 8 then Rd8(src, a) else Rd8(m, a)
{}

lemma PatchRd(mr: Mem, ma: Mem, s1: bv64, s2: bv64)
  ensures forall a {:trigger Rd8(Patch(mr, ma, s1, s2), a)} ::
    Rd8(Patch(mr, ma, s1, s2), a) == if InS(a, s1, s2) then Rd8(ma, a) else Rd8(mr, a)
{
  forall a ensures Rd8(Patch(mr, ma, s1, s2), a) == if InS(a, s1, s2) then Rd8(ma, a) else Rd8(mr, a) {
    Copy8Rd(Copy8(mr, ma, s1), ma, s2, a); Copy8Rd(mr, ma, s1, a);
  }
}

// equal bytes give equal loads
lemma LoadEq(m: Mem, m': Mem, a: bv64, n: nat)
  requires n == 1 || n == 2 || n == 4 || n == 8
  requires forall k: bv64 :: k < n as bv64 ==> Rd8(m, a + k) == Rd8(m', a + k)
  ensures Load(m, a, n) == Load(m', a, n)
{
  assert Rd8(m, a) == Rd8(m', a + 0);
  if n >= 2 { assert Rd8(m, a + 1) == Rd8(m', a + 1); }
  if n >= 4 { assert Rd8(m, a + 2) == Rd8(m', a + 2); assert Rd8(m, a + 3) == Rd8(m', a + 3); }
  if n == 8 {
    assert Rd8(m, a + 4) == Rd8(m', a + 4); assert Rd8(m, a + 5) == Rd8(m', a + 5);
    assert Rd8(m, a + 6) == Rd8(m', a + 6); assert Rd8(m, a + 7) == Rd8(m', a + 7);
  }
}

// bytes of a store
lemma StoreRd(m: Mem, q: bv64, n: nat, nb: bv64, w: bv64, a: bv64)
  requires (n == 1 && nb == 1) || (n == 2 && nb == 2) || (n == 4 && nb == 4) || (n == 8 && nb == 8)
  ensures a - q >= nb ==> Rd8(Store(m, q, n, w), a) == Rd8(m, a)
  ensures a - q < nb ==> Rd8(Store(m, q, n, w), a) == Byte(w, (nb - 1 - (a - q)) as nat)
{ reveal Store(); }

// ================================================================ the step lemmas

// L0 the entry: the slot variables start as the bytes in memory
lemma Init(m: Mem, s1: bv64, s2: bv64)
  ensures Rel(m, m, s1, s2, Load(m, s1, 8), Load(m, s2, 8))
{}

// L1 a lifted store (to slot 1; slot 2 is symmetric), given `assert ea == slot`
lemma SlotStore(mr: Mem, ma: Mem, s1: bv64, s2: bv64, v1: bv64, v2: bv64, v: bv64)
  requires Rel(mr, ma, s1, s2, v1, v2) && Disj(s1, 8, s2)
  ensures Rel(Store(mr, s1, 8, v), ma, s1, s2, v, v2)
{
  var mr' := Store(mr, s1, 8, v);
  forall a ensures !InS(a, s1, s2) ==> Rd8(mr', a) == Rd8(ma, a) { StoreRd(mr, s1, 8, 8, v, a); }
  forall k: bv64 | k < 8 ensures Rd8(mr', s2 + k) == Rd8(mr, s2 + k) { StoreRd(mr, s1, 8, 8, v, s2 + k); }
  LoadEq(mr', mr, s2, 8);
  forall k: bv64 | k < 8 ensures Rd8(mr', s1 + k) == Byte(v, (7 - k) as nat) { StoreRd(mr, s1, 8, 8, v, s1 + k); }
  reveal Store();
}

// L2 a lifted load reads the variable: Rel's second conjunct, nothing to prove

// L3 any other store, given `assert Disj(ra, n, s1) && Disj(ra, n, s2)`
lemma OtherStore(mr: Mem, ma: Mem, s1: bv64, s2: bv64, v1: bv64, v2: bv64, q: bv64, n: nat, nb: bv64, w: bv64)
  requires (n == 1 && nb == 1) || (n == 2 && nb == 2) || (n == 4 && nb == 4) || (n == 8 && nb == 8)
  requires Rel(mr, ma, s1, s2, v1, v2) && Disj(q, nb, s1) && Disj(q, nb, s2)
  ensures Rel(Store(mr, q, n, w), Store(ma, q, n, w), s1, s2, v1, v2)
{
  var mr', ma' := Store(mr, q, n, w), Store(ma, q, n, w);
  forall a | !InS(a, s1, s2) ensures Rd8(mr', a) == Rd8(ma', a) { StoreRd(mr, q, n, nb, w, a); StoreRd(ma, q, n, nb, w, a); }
  forall k: bv64 | k < 8 ensures Rd8(mr', s1 + k) == Rd8(mr, s1 + k) && Rd8(mr', s2 + k) == Rd8(mr, s2 + k) {
    StoreRd(mr, q, n, nb, w, s1 + k); StoreRd(mr, q, n, nb, w, s2 + k);
  }
  LoadEq(mr', mr, s1, 8); LoadEq(mr', mr, s2, 8);
}

// L4 any other load, given the same assertion: both memories give the same value
lemma OtherLoad(mr: Mem, ma: Mem, s1: bv64, s2: bv64, v1: bv64, v2: bv64, q: bv64, n: nat, nb: bv64)
  requires (n == 1 && nb == 1) || (n == 2 && nb == 2) || (n == 4 && nb == 4) || (n == 8 && nb == 8)
  requires Rel(mr, ma, s1, s2, v1, v2) && Disj(q, nb, s1) && Disj(q, nb, s2)
  ensures Load(mr, q, n) == Load(ma, q, n)
{
  forall k: bv64 | k < nb ensures Rd8(mr, q + k) == Rd8(ma, q + k) { assert !InS(q + k, s1, s2); }
  LoadEq(mr, ma, q, n);
}

// L5 an environment step: for every real step there is a lifted one (it satisfies Env's ensures),
// and Rel holds after it. Uses SlotsOK (asserted once at the entry).
lemma EnvSim(h1: bv64, own: bv16, lo: bv64, len: bv64, mr: Mem, ma: Mem, mr': Mem, s1: bv64, s2: bv64, v1: bv64, v2: bv64)
  returns (ma': Mem)
  requires SlotsOK(h1, lo, len, s1, s2) && Rel(mr, ma, s1, s2, v1, v2)
  requires Rely(h1, own, mr, mr') && J(mr') && JR(mr') && StackKeepX(h1, 0, 0, mr, mr')
  ensures Rely(h1, own, ma, ma') && J(ma') && JR(ma') && StackKeepX(h1, 0, 0, ma, ma')
  ensures Rel(mr', ma', s1, s2, v1, v2)
{
  ma' := Patch(mr', ma, s1, s2);
  PatchRd(mr', ma, s1, s2);
  forall a | InS(a, s1, s2) ensures StackR(h1, a) && Rd8(mr', a) == Rd8(mr, a) { InSStack(h1, lo, len, s1, s2, a); }
  reveal Rely();
  NoSlotJ(h1, lo, len, s1, s2, mr', ma');
  forall k: bv64 | k < 8 ensures Rd8(mr', s1 + k) == Rd8(mr, s1 + k) && Rd8(mr', s2 + k) == Rd8(mr, s2 + k) {
    assert InS(s1 + k, s1, s2) && InS(s2 + k, s1, s2);
  }
  LoadEq(mr', mr, s1, 8); LoadEq(mr', mr, s2, 8);
}

// J and JR read no slot byte: memories equal outside the slots agree on them
lemma NoSlotJ(h1: bv64, lo: bv64, len: bv64, s1: bv64, s2: bv64, m: Mem, m': Mem)
  requires SlotsOK(h1, lo, len, s1, s2)
  requires forall a {:trigger Rd8(m', a)} :: !InS(a, s1, s2) ==> Rd8(m', a) == Rd8(m, a)
  ensures J(m) ==> J(m')
  ensures JR(m) ==> JR(m')
{
  forall a | InS(a, s1, s2) ensures !Stable(a) && !RootAddr(a) && (forall k: bv64 :: k < 4 ==> !PteAddr(a - k)) &&
                                   (forall k: bv64 :: k < 8 ==> !RootAddr(a - k)) {
    InSStack(h1, lo, len, s1, s2, a);
  }
  forall a | PteAddr(a) ensures Load(m', a, 4) == Load(m, a, 4) {
    forall k: bv64 | k < 4 ensures Rd8(m, a + k) == Rd8(m', a + k) {
      if InS(a + k, s1, s2) { assert !PteAddr(a + k - k); }
    }
    LoadEq(m, m', a, 4);
  }
  forall a | RootAddr(a) ensures Load(m', a, 8) == Load(m, a, 8) {
    forall k: bv64 | k < 8 ensures Rd8(m, a + k) == Rd8(m', a + k) {
      if InS(a + k, s1, s2) { assert !RootAddr(a + k - k); }
    }
    LoadEq(m, m', a, 8);
  }
  reveal J(); reveal JR();
}

// L6 a call, given `assert CallMiss(c_lo, c_len, s_i)` for each slot, for a callee whose contract
// mentions memory only through MemPost (translator check)
lemma CallSim(h1: bv64, lo: bv64, len: bv64, clo: bv64, clen: bv64, mr: Mem, ma: Mem, mr': Mem, s1: bv64, s2: bv64, v1: bv64, v2: bv64)
  returns (ma': Mem)
  requires SlotsOK(h1, lo, len, s1, s2) && Rel(mr, ma, s1, s2, v1, v2)
  requires CallMiss(clo, clen, s1) && CallMiss(clo, clen, s2)
  requires MemPost(h1, clo, clen, mr, mr')
  ensures MemPost(h1, clo, clen, ma, ma') && Rel(mr', ma', s1, s2, v1, v2)
{
  ma' := Patch(mr', ma, s1, s2);
  PatchRd(mr', ma, s1, s2);
  reveal Kept();
  forall a | InS(a, s1, s2) ensures Rd8(mr', a) == Rd8(mr, a) {
    InSStack(h1, lo, len, s1, s2, a);
    assert clen <= a - clo;
  }
  NoSlotJ(h1, lo, len, s1, s2, mr', ma');
  forall k: bv64 | k < 8 ensures Rd8(mr', s1 + k) == Rd8(mr, s1 + k) && Rd8(mr', s2 + k) == Rd8(mr, s2 + k) {
    assert InS(s1 + k, s1, s2) && InS(s2 + k, s1, s2);
  }
  LoadEq(mr', mr, s1, 8); LoadEq(mr', mr, s2, 8);
}

// L7 the exit: the lifted program's MemPost carries over to the real memory (the slots lie in the hole)
lemma ExitSim(h1: bv64, lo: bv64, len: bv64, m0: Mem, mr: Mem, ma: Mem, s1: bv64, s2: bv64, v1: bv64, v2: bv64)
  requires SlotsOK(h1, lo, len, s1, s2) && Rel(mr, ma, s1, s2, v1, v2)
  requires MemPost(h1, lo, len, m0, ma)
  ensures MemPost(h1, lo, len, m0, mr)
{
  reveal Kept();
  forall a | InS(a, s1, s2) ensures !Stable(a) && !Boot(a) && a - lo < len { InSStack(h1, lo, len, s1, s2, a); }
  NoSlotJ(h1, lo, len, s1, s2, ma, mr);
}
