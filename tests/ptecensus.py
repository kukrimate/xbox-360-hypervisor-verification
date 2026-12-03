#!/usr/bin/env python3
"""Writers of the PTE table (doc/SPEC.md §5.5, the rely of the paging lock 0x6920).

A PTE address (EA 0x68_01f5_0000 + 4i) is formed in hv.bin only by the helpers 0x2d8 (the table's
base) and 0x57c (a page's entry), or loaded from a region descriptor at r2 + 0x1_6680 (D.lo, D.hi).
This lists, per function that calls one of them or names a descriptor: whether it takes the lock
0x6920 (`addi rX, r11, 0x6920` passed to the lock routine 0x1b0) and whether each of its non-stack
stores lies between that acquire and a release (0x1e0) in program order. Functions without the
lock are printed with their callers, to be read by hand (2026-12-03: the boot path only, 0x1958 →
0x364 → 0x3100). Heuristic (linear order, not paths; no PTE pointers kept elsewhere in memory).

  python3 tests/ptecensus.py
"""
import json
import os
import re

H = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HELPERS = (0x2d8, 0x57c)


def main():
    insns = json.load(open(os.path.join(H, "data", "pcode.json")))["insns"]
    pcs = sorted(int(k, 16) for k in insns)
    txt = {pc: insns[hex(pc)]["txt"] for pc in pcs}
    starts = [pc for pc in pcs if txt[pc].startswith("mfspr r12,LR")]

    def fn_of(pc):
        return max([s for s in starts if s <= pc], default=0)

    def target(t):
        m = re.match(r"bla? (0x[0-9a-f]+)$", t)
        return int(m.group(1), 16) if m else None

    cand = set()
    for pc in pcs:
        if target(txt[pc]) in HELPERS or re.search(r"addi r\d+,r\d+,0x6680$", txt[pc]):
            cand.add(fn_of(pc))
    for f in sorted(cand):
        nxt = [s for s in starts if s > f]
        body = [pc for pc in pcs if f <= pc < (nxt[0] if nxt else f + 0x1000)]
        lk = [pc for pc in body if target(txt[pc]) == 0x1b0 and "0x6920" in " ".join(txt[q] for q in body if pc - 16 <= q < pc)]
        rl = [pc for pc in body if target(txt[pc]) == 0x1e0]
        st = [pc for pc in body if re.match(r"st[bhwd]x? ", txt[pc]) and "(r1)" not in txt[pc]]
        if lk and rl:
            out = [hex(p) for p in st if not (min(lk) < p < max(rl))]
            print(f"{f:#x}: lock 0x6920 at {', '.join(hex(p) for p in lk)}; {len(st)} stores; outside the lock: {out or 'none'}")
        else:
            callers = sorted({hex(fn_of(pc)) for pc in pcs if target(txt[pc]) == f})
            print(f"{f:#x}: NO LOCK; {len(st)} stores; callers {callers}")


if __name__ == "__main__":
    main()
