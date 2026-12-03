// The lemmas of lib/ and platform/: generated routines include these files but do not verify them
// (Dafny verifies included files only when asked), so tests/corpus.py verifies them here, with
// --verify-included-files. Added 2026-12-03, when an unproved lemma (CryptBuf) went unnoticed.
include "../lib/Pcode.dfy"
include "../platform/Hv.dfy"
include "../lib/Lift.dfy"
