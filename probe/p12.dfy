// Probe 12: probe 11's slow cases with the argument equality stated first
function U(ea: bv64): bv64
method {:isolate_assertions} P(r: bv64, F: bv64) requires F == 0x80 {
  assert p0: r - F == r - 0x80;
  assert p: U(r - F) == U(r - 0x80);
}
method {:isolate_assertions} L(r: bv64) {
  var ea := r - 0x30;
  var lo := r - 0x80;
  assert l0: ea == lo + 0x50;
  assert l: U(ea) == U(lo + 0x50);
}
method {:isolate_assertions} V(r: bv64) {   // the original local-literal form
  var F: bv64 := 0x80;
  assert v0: r - F == r - 0x80;
  assert v: U(r - F) == U(r - 0x80);
}
