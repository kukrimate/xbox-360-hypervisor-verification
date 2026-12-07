#!/bin/sh
# run.sh FILE.dfy [dafny options]: verify one generated file with the pinned toolchain (setup.sh),
# capped: the whole run in a cgroup of 112 GB (no swap; the machine has 128 GB), each Z3 process at
# 8 GB, 4 solver processes, 60 s per verification condition, 2 h in all (CORES, VTL, MEM, ZMEM,
# WALL override these; 0x36's pieces take up to an hour, doc/pcvr-design.md §20).
# Z3 options: smt.case_split=1 replaces Dafny's default 3, which made bit-vector goals ~40x slower
# (doc/dafny-spike-report.md, "Solver configuration"). smt.relevancy=1 replaces Z3's default 2, under
# which a goal f(a) == f(b) with a == b by bit-vector reasoning took 17 s or timed out
# (probe/p10-p12.dfy).
# RESTART=1: /restartProver, a fresh Z3 for each verification condition. Off by default since
# 2026-12-07: it doubled the CPU (FMake: 410 -> 211 s at 6 cores, same verdicts; each fresh Z3
# re-reads the background, doc/pcvr-design.md §21); kept for the huge methods, where: Costs still vary between runs (0x36's
# H36_c4634: largest goal 207M in one run, 395M in the corpus), but a piece's Z3 processes no longer
# grow (H36_c4718: 10 GB at 12 cores, 20 GB at 8 without; doc/pcvr-design.md §20).
# --type-system-refresh: Dafny 4's default type inference took >15 min on H36 (1 MB, ~34000 untyped
# literals in one method), the refreshed one 18 s; the Boogie it produced for H71, H3d and
# tests/Platform.dfy was byte-identical (doc/pcvr-design.md §19).
T=${PCV_TOOLS:-/llm/pcv-tools}
mkdir -p $T/tmp
export DOTNET_CLI_HOME=$T/dotnet-home TMPDIR=$T/tmp DOTNET_CLI_TELEMETRY_OPTOUT=1 DOTNET_NOLOGO=1
exec systemd-run --user --scope --quiet -p MemoryMax=${MEM:-112G} -p MemorySwapMax=0 \
  timeout ${WALL:-7200} $T/dafny-x/dafny/dafny verify --allow-warnings --type-system-refresh --cores ${CORES:-4} \
  --boogie /proverOpt:O:smt.case_split=1 --boogie /proverOpt:O:smt.relevancy=1 \
  ${RESTART:+--boogie /restartProver} \
  --verification-time-limit ${VTL:-60} \
  --boogie /proverOpt:O:memory_max_size=${ZMEM:-8000} "$@"
