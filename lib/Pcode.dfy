// P-code operation semantics (trusted). Mirrors Pcode/Semantics.lean of the Lean project.
//
// Every value of a varnode of `sz` bytes (1 <= sz <= 8) is held in a bv64, zero-extended:
// a value is "normal" for sz when its bits above 8*sz are 0. Every operation takes the
// sizes it needs and returns a normal value. P-code booleans are 1-byte values 0 or 1.
// Big-endian byte order applies only to memory and to the register file (see Mem.dfy and
// the translator's register mapping); the operations below are on values.

// the value 1 at bv64, for `if c then B1 else 0`: `1 as bv64` was a range-check goal each
// (pcvr ops.rs, 2026-12-07)
const B1: bv64 := 1
function Mask(sz: nat): bv64
  requires 1 <= sz <= 8
{
  if sz == 8 then 0xffff_ffff_ffff_ffff else ((1 as bv64) << (8 * sz)) - 1
}

function B(b: bool): bv64 { if b then 1 else 0 }

// Lean: `(s.read a).setWidth _` on reading an input of another size: truncate or zero-extend.
function Trunc(sz: nat, a: bv64): bv64 requires 1 <= sz <= 8 { a & Mask(sz) }

function Add(sz: nat, a: bv64, b: bv64): bv64 requires 1 <= sz <= 8 { (a + b) & Mask(sz) }
function Sub(sz: nat, a: bv64, b: bv64): bv64 requires 1 <= sz <= 8 { (a - b) & Mask(sz) }
function Mult(sz: nat, a: bv64, b: bv64): bv64 requires 1 <= sz <= 8 { (a * b) & Mask(sz) }
function Div(sz: nat, a: bv64, b: bv64): bv64 requires 1 <= sz <= 8 requires b & Mask(sz) != 0
{ ((a & Mask(sz)) / (b & Mask(sz))) & Mask(sz) }
function And(sz: nat, a: bv64, b: bv64): bv64 requires 1 <= sz <= 8 { (a & b) & Mask(sz) }
function Or(sz: nat, a: bv64, b: bv64): bv64 requires 1 <= sz <= 8 { (a | b) & Mask(sz) }
function Xor(sz: nat, a: bv64, b: bv64): bv64 requires 1 <= sz <= 8 { (a ^ b) & Mask(sz) }
function Negate(sz: nat, a: bv64): bv64 requires 1 <= sz <= 8 { (!a) & Mask(sz) }
function TwoComp(sz: nat, a: bv64): bv64 requires 1 <= sz <= 8 { (0 - a) & Mask(sz) }
// LZCOUNT: the leading zero bits of a, an input of sz bytes; by binary search (no recursion, so Z3
// sees bit-vector terms only). tests/PcodeTest.dfy checks examples.
function ClzStep(k: bv64, n: bv64, x: bv64): (bv64, bv64) requires 1 <= k <= 32 {
  if x >> (64 - k) == 0 then (n + k, x << k) else (n, x)
}
function Clz64(x: bv64): bv64 {
  if x == 0 then 64 else
  var a := ClzStep(32, 0, x); var b := ClzStep(16, a.0, a.1); var c := ClzStep(8, b.0, b.1);
  var d := ClzStep(4, c.0, c.1); var e := ClzStep(2, d.0, d.1); var f := ClzStep(1, e.0, e.1);
  f.0
}
function LzCount(sz: nat, a: bv64): bv64 requires 1 <= sz <= 8 { Clz64(a & Mask(sz)) - (64 - 8 * sz) as bv64 }

// comparisons: operands of size sz (the second truncated/extended to sz as in Lean)
function Equal(sz: nat, a: bv64, b: bv64): bv64 requires 1 <= sz <= 8 { B(a & Mask(sz) == b & Mask(sz)) }
function NotEqual(sz: nat, a: bv64, b: bv64): bv64 requires 1 <= sz <= 8 { B(a & Mask(sz) != b & Mask(sz)) }
function Less(sz: nat, a: bv64, b: bv64): bv64 requires 1 <= sz <= 8 { B(a & Mask(sz) < b & Mask(sz)) }
function SExt(insz: nat, outsz: nat, a: bv64): bv64
  requires 1 <= insz <= 8 && 1 <= outsz <= 8
{
  var x := a & Mask(insz);
  (if (x >> (8 * insz - 1)) & 1 == 1 then x | !Mask(insz) else x) & Mask(outsz)
}
function SLess(sz: nat, a: bv64, b: bv64): bv64 requires 1 <= sz <= 8
{ B((SExt(sz, 8, a) ^ 0x8000_0000_0000_0000) < (SExt(sz, 8, b) ^ 0x8000_0000_0000_0000)) }
// INT_CARRY: unsigned overflow of a + b at size sz
function Carry(sz: nat, a: bv64, b: bv64): bv64 requires 1 <= sz <= 8
{
  var x := a & Mask(sz); var y := b & Mask(sz);
  if sz == 8 then B(x + y < x) else B((x + y) >> (8 * sz) != 0)
}

// shifts: the amount is a value of any size; an amount >= the width gives 0 (sign fill for SRIGHT),
// as Lean's `<<<`/`>>>`/`sshiftRight` by `toNat`
function Left(sz: nat, a: bv64, n: bv64): bv64 requires 1 <= sz <= 8
{ if n >= 8 * sz as bv64 then 0 else ((a & Mask(sz)) << n) & Mask(sz) }
function Right(sz: nat, a: bv64, n: bv64): bv64 requires 1 <= sz <= 8
{ if n >= 8 * sz as bv64 then 0 else (a & Mask(sz)) >> n }
function SRight(sz: nat, a: bv64, n: bv64): bv64 requires 1 <= sz <= 8
{
  var x := SExt(sz, 8, a);
  var neg := (x >> 63) == 1;
  (if n >= 64 then (if neg then 0xffff_ffff_ffff_ffff else 0)
   else if neg then !((!x) >> n) else x >> n) & Mask(sz)
}

function ZExt(insz: nat, outsz: nat, a: bv64): bv64 requires 1 <= insz <= 8 && 1 <= outsz <= 8
{ (a & Mask(insz)) & Mask(outsz) }

// SUBPIECE: drop the c low bytes of a (size insz), keep outsz bytes
function SubPiece(insz: nat, c: nat, outsz: nat, a: bv64): bv64
  requires 1 <= insz <= 8 && 1 <= outsz <= 8 && c < 8
{ ((a & Mask(insz)) >> (8 * c)) & Mask(outsz) }

function BoolNegate(a: bv64): bv64 { (a ^ 1) & 0xff }
function BoolAnd(a: bv64, b: bv64): bv64 { (a & b) & 0xff }
function BoolOr(a: bv64, b: bv64): bv64 { (a | b) & 0xff }

// Registers: a canonical register of `rsz` bytes at register-space offset `roff` holds the
// big-endian bytes roff .. roff+rsz-1; a varnode (off, sz) inside it is the bits
// [8*(roff+rsz-off-sz), 8*(roff+rsz-off)) of its value.
function RegRd(rsz: nat, sh: nat, sz: nat, r: bv64): bv64
  requires 1 <= sz <= 8 && sh < 64
{ (r >> sh) & Mask(sz) }
function RegWr(rsz: nat, sh: nat, sz: nat, r: bv64, v: bv64): bv64
  requires 1 <= sz <= 8 && 1 <= rsz <= 8 && sh < 64
{ ((r & !(Mask(sz) << sh)) | ((v & Mask(sz)) << sh)) & Mask(rsz) }
