#!/usr/bin/env python3
"""Translate the spec corpus and verify every routine; compare the failures with tests/expected.txt.

The translation runs the differential test of SSA construction and the optimizer (pcvr --difftest,
1000 random inputs per routine; doc/pcvr-design.md) and the unit tests (cargo test) first, then
verifies the P-code examples (tests/PcodeTest.dfy) and the lemmas of lib/ and platform/
(tests/Platform.dfy, under the same resource cap), which the generated routines include without
verifying.

    tests/corpus.py [OUT_DIR]      (default: out/)

Each verification condition is capped by Z3's resource count (RLIMIT, default 400M), which does not
depend on the machine's load. It is not reproducible either: the same condition has cost from 28M to
137M in different runs (doc/pcvr-design.md, "Measuring"), so the cap is ~3x the worst seen. The time
limits (VTL 300 s per condition, WALL 10800 s per routine) are only a backstop: under the corpus's
load some of 0x36's goals take 150-270 s within the cap, its head about 6500 s at 10 cores (§20).
JOBS (default 2) routines verify at once, each with CORES (default 12) solver processes and
112/JOBS GB of memory (MEM): each solver holds a copy of the method's conditions, and one of 0x36's
pieces (H36_c4b90) took more than 37 GB at 10 cores (killed by the cgroup's OOM killer).

A failure is reported at the instruction whose `// @0x...` comment precedes the failing line.
"""
import json, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

H = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(H, "out")
# in dependency order: a routine may call those before it
SPECS = ["handler", "lock", "release", "getversion", "memset", "far", "h5d", "refill", "syscall", "helpers", "assumed", "handlers", "farstubs", "farlocks", "kbuf", "settings", "exvault", "keys", "rsa", "revoke", "revlist", "license", "imgkey", "shim", "bootldr", "update", "getkey", "dvd", "setkey"]

# Verdict cache (2026-12-07). A routine's verdict is a function of its generated file, everything
# that file includes (transitively: lib/, platform/, its callees' files, Tables.dfy), run.sh and the
# limits; the resource limit makes it deterministic. So the corpus re-verifies a routine only when
# that fingerprint changes: a batch costs its changed routines, not the whole corpus (a full run took
# 4 h at 2 x 12 cores on 251 routines). Time-outs depend on the machine's speed and are never
# cached. FULL=1 ignores the cache (and refills it).
CACHE = os.environ.get("VCACHE", "/llm/pcv-tools/vcache")

def fingerprint(f, rlimit, vtl):
    import hashlib
    h = hashlib.sha256()
    for x in (open(os.path.join(H, "run.sh"), "rb").read(), rlimit.encode(), vtl.encode()):
        h.update(hashlib.sha256(x).digest())
    seen = set()
    def walk(p):
        p = os.path.realpath(p)
        if p in seen:
            return
        seen.add(p)
        t = open(p, "rb").read()
        h.update(hashlib.sha256(t).digest())
        for inc in re.findall(rb'^include "([^"]+)"', t, re.M):
            walk(os.path.join(os.path.dirname(p), inc.decode()))
    walk(f)
    return h.hexdigest()

def expected():
    exp = set()
    for l in open(os.path.join(H, "tests/expected.txt")):
        l = l.split("#")[0].split()
        if l:
            exp.add((l[0], l[1]))
    return exp

def at_pc(lines, n):
    for i in range(n - 1, -1, -1):
        m = re.search(r"// @(0x[0-9a-f]+):", lines[i])
        if m:
            return m.group(1)
    return "entry"

def main():
    os.makedirs(OUT, exist_ok=True)
    ut = subprocess.run(["cargo", "test", "--release", "--offline", "-q"], cwd=os.path.join(H, "pcvr"), capture_output=True, text=True)
    if ut.returncode:
        print(ut.stdout + ut.stderr); return 1
    # `cargo test` need not rebuild the binary: build it, so the translation is the current code's
    bd = subprocess.run(["cargo", "build", "--release", "--offline", "-q"], cwd=os.path.join(H, "pcvr"), capture_output=True, text=True)
    if bd.returncode:
        print(bd.stdout + bd.stderr); return 1
    tr = subprocess.run([os.path.join(H, "pcvr/target/release/pcvr"), "--difftest", "1000", "-o", OUT] +
                        [os.path.join(H, "specs", s + ".pcvs") for s in SPECS], capture_output=True, text=True)
    if tr.returncode:
        print(tr.stdout + tr.stderr); return 1
    for l in tr.stdout.splitlines():
        if "difftest" in l or "table call" in l:
            print(l)
    # the examples of lib/Pcode.dfy's non-trivial operations
    pt = subprocess.run([os.path.join(H, "run.sh"), os.path.join(H, "tests/PcodeTest.dfy")], capture_output=True, text=True, cwd=os.path.join(H, "tests"))
    if "0 errors" not in pt.stdout:
        print("tests/PcodeTest.dfy: " + pt.stdout.strip()); return 1
    # the lemmas the routines use: generated files include lib/ and platform/ without verifying them;
    # capped by resource count as the routines are, the time limit only a backstop
    rlimit = os.environ.get("RLIMIT", "400000000")
    pf = subprocess.run([os.path.join(H, "run.sh"), os.path.join(H, "tests/Platform.dfy"), "--verify-included-files",
                         "--resource-limit", rlimit], capture_output=True, text=True, cwd=os.path.join(H, "tests"),
                        env=dict(os.environ, VTL="300"))
    if not re.search(r"\d+ verified, 0 errors\s*$", pf.stdout.strip()):
        print("tests/Platform.dfy: " + pf.stdout.strip()); return 1
    print("tests/Platform.dfy: " + pf.stdout.strip().splitlines()[-1])
    # a routine with cut points is a file per method (doc/pcvr-design.md §20): "NAME_cADDR: cut of NAME"
    names = re.findall(r"^(\w+): (?:\d+ instructions|contract|data tables|cut of)", tr.stdout, re.M)
    # failures compare by routine and pc, not by piece: pcvr places cuts itself (cutplace.rs), so
    # which piece holds a pc can change between runs (a piece's own name: NAME_cADDR)
    base = dict(re.findall(r"^(\w+): cut of (\w+)", tr.stdout, re.M))
    whole = lambda x: base.get(x) or re.sub(r"_c[0-9a-f]+$", "", x)
    # ONLY=A,B: verify these routines alone and compare only their expected failures, to finish a
    # run cut short over the routines whose generated files changed (a partial check, so stated)
    only = [x for x in os.environ.get("ONLY", "").split(",") if x]
    if only:
        missing = [x for x in only if x not in names]
        if missing:
            print("ONLY names no routine: " + ", ".join(missing)); return 1
        names = only
    jobs = int(os.environ.get("JOBS", "2"))
    # run.sh caps each run's memory (MEM): share 112 GB of the 128 GB among the parallel runs
    wall = os.environ.get("WALL", "10800")
    env = dict(os.environ, CORES=os.environ.get("CORES", "12"), VTL=os.environ.get("VTL", "300"), WALL=wall,
               MEM=os.environ.get("MEM", f"{112 // jobs}G"))
    full = os.environ.get("FULL") == "1"
    os.makedirs(CACHE, exist_ok=True)
    def verify(n):
        f = os.path.join(OUT, n + ".dfy")
        key = os.path.join(CACHE, fingerprint(f, rlimit, env["VTL"]) + ".json")
        if not full and os.path.exists(key):
            c = json.load(open(key))
            return c["line"] + " (cached)", {tuple(e) for e in c["errs"]}, c["ok"]
        r = subprocess.run(["timeout", wall, os.path.join(H, "run.sh"), f, "--resource-limit", rlimit,
                            "--progress", "Batch"], capture_output=True, text=True, env=env, cwd=OUT)
        # each goal's cost from the progress lines: Dafny's text logger aborted (SIGABRT) on 0x36's
        # pieces after ~20 minutes, the same runs without it verified
        rc = [int(x) for x in re.findall(r"resource count: (\d+)", r.stdout)]
        lines = open(f).read().split("\n")
        errs = sorted({(n, at_pc(lines, int(m))) for m in re.findall(rf"{n}\.dfy\((\d+),\d+\): Error", r.stdout)})
        summ = re.search(r"\d+ verified, \d+ errors?(, \d+ (time outs?|out of resource))*", r.stdout)
        line = (f"{n}: {summ.group(0) if summ else 'no result (exit %d)' % r.returncode}; largest {max(rc, default=0) / 1e6:.1f}M"
                + "".join(f"; fails at {e[1]}" for e in errs))
        if summ and "time out" not in summ.group(0):
            json.dump({"line": line, "errs": sorted(errs), "ok": True}, open(key, "w"))
        return line, set(errs), bool(summ)
    # JOBS routines at once, CORES solvers each: the verdicts do not depend on the load (resource caps)
    got = set(); bad = 0
    with ThreadPoolExecutor(jobs) as ex:
        for line, errs, ok in ex.map(verify, names):
            print(line, flush=True)
            bad += not ok
            got.update(errs)
    exp = {(whole(e[0]), e[1]) for e in expected() if not only or e[0] in only or whole(e[0]) in map(whole, only)}
    got = {(whole(e[0]), e[1]) for e in got}
    for e in sorted(got - exp):
        print(f"UNEXPECTED failure: {e[0]} at {e[1]}"); bad += 1
    for e in sorted(exp - got):
        print(f"expected failure did not occur: {e[0]} at {e[1]}"); bad += 1
    part = f" (partial: {len(only)} routines)" if only else ""
    print(("corpus OK" if not bad else f"corpus FAILED ({bad})") + part)
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main())
