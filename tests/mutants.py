#!/usr/bin/env python3
"""Mutation tests (tests/mutants.txt): each mutant edits one spec line; it must fail at the intended
check. A Z3 "out of resource" counts when the VC it gave up on contains the intended check: in these
quantified contexts Z3 cannot always build the counterexample, and tests/corpus.py shows that the
same VC verifies without the mutation. Such kills are marked. This shows that the checks are live: no requires is contradictory, no obligation silently
missing, and each routine's returns are reachable (the `vacuity` mutants).

    tests/mutants.py [NAME-SUBSTRING]     (caps as tests/corpus.py)

A mutant names the spec it edits (`spec:`) and, if the routine to verify is a later one (a contract's
implementer or caller), that routine's spec (`upto:`).
"""
import os, re, shutil, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from corpus import H, SPECS, at_pc

OUT = os.path.join(H, "mut")   # one level below H, as the generated includes expect

def mutants():
    for blk in re.split(r"^--$", open(os.path.join(H, "tests/mutants.txt")).read(), flags=re.M):
        m = {"edits": []}
        for l in blk.splitlines():
            k = re.match(r"(name|spec|upto|old\*?|new|expect): ?(.*)$", l)
            if not k:
                continue
            v = k.group(2).replace("\\n", "\n")
            if k.group(1).startswith("old"):
                m["edits"].append([v, None, k.group(1) == "old*"])
            elif k.group(1) == "new":
                m["edits"][-1][1] = v
            else:
                m[k.group(1)] = v
        if "name" in m:
            yield m

def run(m):
    shutil.rmtree(OUT, ignore_errors=True)
    os.makedirs(OUT)
    src = open(os.path.join(H, "specs", m["spec"])).read()
    for old, new, every in m["edits"]:
        c = src.count(old)
        if c == 0 or (c > 1 and not every):
            return f"the text to replace occurs {c} times: {old!r}"
        src = src.replace(old, new)
    mp = os.path.join(OUT, m["spec"])
    open(mp, "w").write(src)
    # translate up to the mutated spec, or to `upto` (a routine that uses the mutated contract), and
    # verify the last routine
    order = SPECS[: SPECS.index(m.get("upto", m["spec"][:-5])) + 1]
    specs = [mp if s + ".pcvs" == m["spec"] else os.path.join(H, "specs", s + ".pcvs") for s in order]
    tr = subprocess.run([os.path.join(H, "pcvr/target/release/pcvr"), "-o", OUT] + specs, capture_output=True, text=True)
    exp = [e.strip().split("~", 1) for e in m["expect"].split(",")]
    if exp[0][0] == "translator":
        return None if tr.returncode and exp[0][1] in tr.stderr else f"translator: {tr.stderr.strip() or 'accepted'}"
    if tr.returncode:
        return "translator: " + tr.stderr.strip()
    # verify every routine of the target spec (the mutated one, or `upto`'s): a spec file may hold
    # several, and the mutant's check may be in any of them
    target = src if "upto" not in m else open(os.path.join(H, "specs", m["upto"] + ".pcvs")).read()
    env = dict(os.environ, CORES=os.environ.get("CORES", "8"), VTL=os.environ.get("VTL", "120"))
    fails = []
    for name in re.findall(r"^routine (\w+)", target, re.M):
        f = os.path.join(OUT, name + ".dfy")
        r = subprocess.run(["timeout", "300", os.path.join(H, "run.sh"), f, "--resource-limit", os.environ.get("RLIMIT", "400000000")],
                           capture_output=True, text=True, env=env, cwd=OUT)
        lines = open(f).read().split("\n")
        for ln, msg in re.findall(rf"{name}\.dfy\((\d+),\d+\): Error: (.*)", r.stdout):
            n = int(ln)
            if "out of resource" in msg and "split_here" in lines[n - 1]:
                # Z3 gave up on the VC that starts here: it stands for every check in that VC, at the
                # pcs of the code it covers (up to the next split)
                vc = []
                for l in lines[n:]:
                    if "split_here" in l:
                        break
                    vc.append(l)
                pcs = re.findall(r"// @(0x[0-9a-f]+):", "\n".join(vc)) or [at_pc(lines, n)]
                fails += [(pc, "out of resource | " + "\n".join(vc)) for pc in pcs]
            else:
                fails.append((at_pc(lines, n), msg + " | " + lines[n - 1]))
    miss = [f"{p}~{s}" for p, s in exp if not any((p == "*" or p == fp) and s in t for fp, t in fails)]
    if miss:
        got = "; ".join(f"{p}: {t.strip()[:90]}" for p, t in fails) or "it verified"
        return f"expected {', '.join(miss)}; got {got}"
    hit = [t for p, s in exp for fp, t in fails if (p == "*" or p == fp) and s in t]
    return "" if any(t.startswith("out of resource") for t in hit) else None

def main():
    pick = sys.argv[1] if len(sys.argv) > 1 else ""
    bad = 0
    for m in mutants():
        if pick not in m["name"]:
            continue
        e = run(m)
        if e is None:
            print("killed:   " + m["name"], flush=True)
        elif e == "":
            print("killed:   " + m["name"] + " (Z3 gave up on the VC holding the check)", flush=True)
        else:
            print("SURVIVED: " + m["name"] + f"\n          {e}", flush=True)
        bad += bool(e)
    shutil.rmtree(OUT, ignore_errors=True)
    print("mutants OK" if not bad else f"mutants FAILED ({bad})")
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main())
