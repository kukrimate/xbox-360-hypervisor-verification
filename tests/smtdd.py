#!/usr/bin/env python3
"""Delta-debug an expensive Boogie/Dafny SMT query (doc/pcvr-design.md, Measuring).

Given a query that exhausts Z3's resource limit, find a minimal set of facts that still exhausts
it, by ddmin (Zeller's delta debugging). Two modes:
- hypotheses (default): the conjuncts of the left side of each `=>` in the VC, replaced by `true`;
- --axioms: the top-level asserts before the VC (the prelude), dropped.
Both only weaken the formula, so a smaller query that still runs out of resources shows where the
cost is. "Hard" means Z3 used the whole resource limit (or timed out); `sat`/`unknown` with
resources left means a needed fact was removed and does not count.

Get the query with the legacy CLI, e.g.
  dafny /compile:0 /normalizeNames:0 /rlimit:30000000 /proverLog:Q-@PROC@.smt2 X.dfy
(each split is one file), lower its `(set-option :rlimit ...)` to about 30M, then
  python3 tests/smtdd.py Q-...split7.smt2 WORKDIR [--axioms]
It prints the minimal facts and writes WORKDIR/min.smt2.
"""
import concurrent.futures as cf
import os
import re
import subprocess
import sys

Z3 = os.environ.get("Z3", "/llm/pcv-tools/dafny-x/dafny/z3/bin/z3-4.12.1")


def tokens(s):
    return re.findall(r'\(|\)|\|[^|]*\||"[^"]*"|[^\s()|"]+', s)


def parse(ts):
    st = [[]]
    for t in ts:
        if t == "(":
            st.append([])
        elif t == ")":
            x = st.pop()
            st[-1].append(x)
        else:
            st[-1].append(t)
    return st[0]


def show(n):
    return n if isinstance(n, str) else "(" + " ".join(show(c) for c in n) + ")"


def top_level(s):
    """the top-level s-expressions of s"""
    out, d, st = [], 0, None
    for k, ch in enumerate(s):
        if ch == "(":
            if d == 0:
                st = k
            d += 1
        elif ch == ")":
            d -= 1
            if d == 0:
                out.append(s[st:k + 1])
    return out


def hard(text, path, limit):
    with open(path, "w") as f:
        f.write(text)
    o = subprocess.run([Z3, "-T:60", path], capture_output=True, text=True).stdout
    m = re.search(r":rlimit (\d+)", o)
    return o.startswith("timeout") or (m is not None and int(m.group(1)) >= limit * 0.97)


def ddmin(items, test):
    cur, n = set(items), 2
    while len(cur) >= 2:
        L = sorted(cur)
        sz = (len(L) + n - 1) // n
        parts = [set(L[a:a + sz]) for a in range(0, len(L), sz)]
        cands = [("s", p) for p in parts] + [("c", cur - p) for p in parts]
        with cf.ThreadPoolExecutor(6) as ex:
            res = list(ex.map(lambda x: test(x[1][1], x[0]), enumerate(cands)))
        hit = [c for c, r in zip(cands, res) if r]
        if hit:
            kind, cur = min(hit, key=lambda c: len(c[1]))
            n = 2 if kind == "s" else max(n - 1, 2)
            print("->", len(cur), flush=True)
        elif n < len(cur):
            n = min(len(cur), 2 * n)
        else:
            break
    return cur


def main():
    src, work = open(sys.argv[1]).read(), sys.argv[2]
    axioms = "--axioms" in sys.argv
    os.makedirs(work, exist_ok=True)
    m = re.search(r"\(set-option :rlimit (\d+)\)", src)
    limit = int(m.group(1)) if m else 0
    i, j = src.index("(assert (not"), src.index("(check-sat)")
    if axioms:
        cmds = top_level(src[:i])
        ax = [k for k, c in enumerate(cmds) if c.startswith("(assert")]
        build = lambda keep: "\n".join(c for k, c in enumerate(cmds) if k not in ax or k in keep) + "\n" + src[i:]
        items, label = ax, lambda k: cmds[k]
    else:
        tree = parse(tokens(src[i:j]))
        slots = []

        def walk(n):
            if isinstance(n, list):
                if n and n[0] == "=>" and isinstance(n[1], list):
                    if n[1] and n[1][0] == "and":
                        slots.extend((n[1], k) for k in range(1, len(n[1])))
                    else:
                        slots.append((n, 1))
                for c in n:
                    walk(c)
        walk(tree)
        orig = [p[k] for p, k in slots]

        def build(keep):
            for x, (p, k) in enumerate(slots):
                p[k] = orig[x] if x in keep else "true"
            return src[:i] + "\n".join(show(t) for t in tree) + "\n" + src[j:]
        items, label = range(len(slots)), lambda x: show(orig[x])
    print(("axioms" if axioms else "hypotheses"), len(items), "rlimit", limit, flush=True)
    test = lambda keep, tag: hard(build(keep), os.path.join(work, "t%s.smt2" % tag), limit)
    assert test(set(items), "all"), "the query is not hard at its rlimit"
    cur = ddmin(items, test)
    print("MINIMAL", len(cur))
    for k in sorted(cur):
        print(" ", label(k)[:400])
    with open(os.path.join(work, "min.smt2"), "w") as f:
        f.write(build(cur))


if __name__ == "__main__":
    main()
