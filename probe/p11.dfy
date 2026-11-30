// Probe 11: which ways of naming a constant keep congruence cheap?
function U(ea: bv64): bv64
const K: bv64 := 0x80
method {:isolate_assertions} A(r: bv64) {         // a local bound to a non-literal expression
  var x := r - 0x80;
  assert a: U(x) == U(r - 0x80);
}
method {:isolate_assertions} C(r: bv64) {         // a module constant
  assert c: U(r - K) == U(r - 0x80);
}
method {:isolate_assertions} P(r: bv64, F: bv64) requires F == 0x80 {   // a parameter fixed by requires
  assert p: U(r - F) == U(r - 0x80);
}
method {:isolate_assertions} L(r: bv64) {         // literal everywhere, through a local address
  var ea := r - 0x30;
  var lo := r - 0x80;
  assert l: U(ea) == U(lo + 0x50);
}
