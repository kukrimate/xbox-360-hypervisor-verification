#!/bin/sh
# run.sh FILE.dfy [dafny options]: verify one generated file with the pinned toolchain (setup.sh),
# capped: the whole run in a cgroup of 12 GB (no swap), each Z3 process at 2.5 GB, 4 solver
# processes, 60 s per verification condition (CORES, VTL, MEM override these).
# Z3 options: smt.case_split=1 replaces Dafny's default 3, which made bit-vector goals ~40x slower
# (doc/dafny-spike-report.md, "Solver configuration"). smt.relevancy=1 replaces Z3's default 2, under
# which a goal f(a) == f(b) with a == b by bit-vector reasoning took 17 s or timed out
# (probe/p10-p12.dfy).
T=${PCV_TOOLS:-/llm/pcv-tools}
mkdir -p $T/tmp
export DOTNET_CLI_HOME=$T/dotnet-home TMPDIR=$T/tmp DOTNET_CLI_TELEMETRY_OPTOUT=1 DOTNET_NOLOGO=1
exec systemd-run --user --scope --quiet -p MemoryMax=${MEM:-12G} -p MemorySwapMax=0 \
  timeout 1800 $T/dafny-x/dafny/dafny verify --allow-warnings --cores ${CORES:-4} \
  --boogie /proverOpt:O:smt.case_split=1 --boogie /proverOpt:O:smt.relevancy=1 \
  --verification-time-limit ${VTL:-60} \
  --boogie /proverOpt:O:memory_max_size=2500 "$@"
