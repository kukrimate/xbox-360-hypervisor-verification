// Probe 10: probe 9's B with no library included
function U(ea: bv64): bv64
method {:isolate_assertions} B(r: bv64) {
  var F: bv64 := 0x80;
  assert y0: r - F == r - 0x80;
  assert y: U(r - F) == U(r - 0x80);
  assert z: U(r - 0x80) == U(r - 0x80);
}
