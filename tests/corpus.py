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
limits (VTL 120 s per condition, 300 s per routine) are only a backstop.

A failure is reported at the instruction whose `// @0x...` comment precedes the failing line.
"""
import os, re, subprocess, sys

H = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(H, "out")
# in dependency order: a routine may call those before it
SPECS = ["handler", "lock", "release", "getversion", "memset", "far", "h5d", "refill", "syscall", "helpers", "assumed", "handlers", "farstubs", "farlocks", "kbuf", "settings", "exvault", "keys", "rsa", "revoke", "revlist", "license", "imgkey", "shim"]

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
    names = re.findall(r"^(\w+): (?:\d+ instructions|contract|data tables)", tr.stdout, re.M)
    env = dict(os.environ, CORES=os.environ.get("CORES", "8"), VTL=os.environ.get("VTL", "120"))
    got = set(); bad = 0
    for n in names:
        f = os.path.join(OUT, n + ".dfy")
        log = os.path.join(OUT, n + ".log")
        r = subprocess.run(["timeout", "300", os.path.join(H, "run.sh"), f, "--resource-limit", rlimit,
                            "--log-format", f"text;LogFileName={log}"], capture_output=True, text=True, env=env, cwd=OUT)
        rc = [int(x) for x in re.findall(r"Resource count: (\d+)", open(log).read())] if os.path.exists(log) else []
        lines = open(f).read().split("\n")
        errs = sorted({(n, at_pc(lines, int(m))) for m in re.findall(rf"{n}\.dfy\((\d+),\d+\): Error", r.stdout)})
        summ = re.search(r"\d+ verified, \d+ errors?(, \d+ (time outs?|out of resource))*", r.stdout)
        print(f"{n}: {summ.group(0) if summ else 'no result (exit %d)' % r.returncode}; largest {max(rc, default=0) / 1e6:.1f}M"
              + "".join(f"; fails at {e[1]}" for e in errs))
        if not summ:
            bad += 1
        got.update(errs)
    exp = expected()
    for e in sorted(got - exp):
        print(f"UNEXPECTED failure: {e[0]} at {e[1]}"); bad += 1
    for e in sorted(exp - got):
        print(f"expected failure did not occur: {e[0]} at {e[1]}"); bad += 1
    print("corpus OK" if not bad else f"corpus FAILED ({bad})")
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main())
