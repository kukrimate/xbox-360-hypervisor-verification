// Examples of the P-code operations whose Dafny definitions are not one bit-vector operator
// (lib/Pcode.dfy), against their meaning in the P-code reference. Verified by tests/corpus.py.
include "../lib/Pcode.dfy"

method LzCountExamples() {
  assert LzCount(4, 0) == 32;
  assert LzCount(4, 1) == 31;
  assert LzCount(4, 0x8000_0000) == 0;
  assert LzCount(4, 0x1_0000) == 15;
  assert LzCount(4, 0xffff_ffff_0000_0000) == 32;   // the input is the low 4 bytes
  assert LzCount(8, 0) == 64;
  assert LzCount(8, 0x8000_0000_0000_0000) == 0;
  assert LzCount(8, 0x0000_0000_0000_0300) == 54;
  assert LzCount(1, 0x01) == 7;
}
