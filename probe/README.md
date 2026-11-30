# Probes

Small Dafny files that settled one question each, cited by the documents:
- `p10.dfy`–`p12.dfy`: under Z3's default `smt.relevancy=2`, a goal f(a) == f(b), with a == b known
  only by bit-vector reasoning, took 17 s or timed out; with `smt.relevancy=1` it is immediate
  (`run.sh`).
- `lift/toy/`: the obligations of the stack-slot lifting on a toy routine (`toy.dfy`), and four
  mutants (`m1`–`m4`), each of which must fail at the intended line (doc/pcvr-design.md, "Why this is
  sound").
- `lift/sim.dfy`: the start of a Dafny proof of the lifting's per-step lemmas, unfinished (SPEC A16).

The other probes of the spike, and its scratch outputs, are in `/llm/pcv-spike`, outside this
repository.
