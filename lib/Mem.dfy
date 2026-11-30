// Byte-addressed memory (trusted axioms). Mirrors `Bytes`, `readBE`, `writeBE` of Pcode/Semantics.lean.
// `Mem` is abstract; its only facts are the read-over-write axiom of Wr8 and of Zero (a block of
// zero bytes). Loads and stores of 1, 2, 4 and 8 bytes are big-endian compositions of bytes.

type Mem(==, !new)

function {:axiom} Rd8(m: Mem, a: bv64): bv8

function {:axiom} Wr8(m: Mem, a: bv64, v: bv8): (r: Mem)
  ensures forall b {:trigger Rd8(r, b)} :: Rd8(r, b) == if b == a then v else Rd8(m, b)

// n zero bytes from a (dcbzl: 128)
function {:axiom} Zero(m: Mem, a: bv64, n: bv64): (r: Mem)
  ensures forall b {:trigger Rd8(r, b)} :: Rd8(r, b) == if b - a < n then 0 else Rd8(m, b)

function Byte(v: bv64, k: nat): bv8 requires k < 8 { ((v >> (8 * k)) & 0xff) as bv8 }

function Load(m: Mem, a: bv64, sz: nat): bv64
  requires sz == 1 || sz == 2 || sz == 4 || sz == 8
{
  if sz == 1 then Rd8(m, a) as bv64
  else if sz == 2 then (Rd8(m, a) as bv64 << 8) | Rd8(m, a + 1) as bv64
  else if sz == 4 then (Rd8(m, a) as bv64 << 24) | (Rd8(m, a + 1) as bv64 << 16)
                     | (Rd8(m, a + 2) as bv64 << 8) | Rd8(m, a + 3) as bv64
  else (Rd8(m, a) as bv64 << 56) | (Rd8(m, a + 1) as bv64 << 48) | (Rd8(m, a + 2) as bv64 << 40)
     | (Rd8(m, a + 3) as bv64 << 32) | (Rd8(m, a + 4) as bv64 << 24) | (Rd8(m, a + 5) as bv64 << 16)
     | (Rd8(m, a + 6) as bv64 << 8) | Rd8(m, a + 7) as bv64
}

// the most significant byte at the lowest address. Opaque: the generated code only passes it on;
// the frame lemma KeptStore looks inside.
opaque function Store(m: Mem, a: bv64, sz: nat, v: bv64): Mem
  requires sz == 1 || sz == 2 || sz == 4 || sz == 8
{
  if sz == 1 then Wr8(m, a, Byte(v, 0))
  else if sz == 2 then Wr8(Wr8(m, a, Byte(v, 1)), a + 1, Byte(v, 0))
  else if sz == 4 then
    Wr8(Wr8(Wr8(Wr8(m, a, Byte(v, 3)), a + 1, Byte(v, 2)), a + 2, Byte(v, 1)), a + 3, Byte(v, 0))
  else
    Wr8(Wr8(Wr8(Wr8(Wr8(Wr8(Wr8(Wr8(m, a, Byte(v, 7)), a + 1, Byte(v, 6)), a + 2, Byte(v, 5)),
      a + 3, Byte(v, 4)), a + 4, Byte(v, 3)), a + 5, Byte(v, 2)), a + 6, Byte(v, 1)), a + 7, Byte(v, 0))
}
