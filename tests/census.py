#!/usr/bin/env python3
"""Writers of HV data cells (doc/SPEC.md §5.5): every store in the image whose address is r2 + a
constant offset in [LO, HI), with the function it is in.

A linear scan of data/pcode.json: per function (from its `mfspr r12,LR`), the registers holding
r2 + c through addis/addi and register moves; indexed stores (stbx, ...) with such a base are
listed with "+idx". Heuristic and incomplete (no paths, no pointers loaded from memory): it finds
candidate writers for the protection map; the verification of each writer is what checks it.

  python3 tests/census.py 0x16680 0x16720
"""
import json
import os
import re
import sys

H = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def main():
    insns = json.load(open(os.path.join(H, "data", "pcode.json")))["insns"]
    lo, hi = int(sys.argv[1], 16), int(sys.argv[2], 16)
    base, fn = {}, 0
    for pc in sorted(int(k, 16) for k in insns):
        t = insns[hex(pc)]["txt"]
        op, _, rest = t.partition(" ")
        a = rest.split(",")
        if t.startswith("mfspr r12,LR"):
            base, fn = {}, pc
        if op.startswith("st"):
            m = re.match(r"(-?0x[0-9a-f]+)\((r\d+)\)", a[-1])
            if m and m.group(2) in base:
                off = base[m.group(2)] + int(m.group(1), 16)
                if lo <= off < hi:
                    print("%#x %#x %-28s r2+%#x" % (fn, pc, t, off))
            elif op.endswith("x") and len(a) == 3 and (a[1] in base or a[2] in base):
                b = base.get(a[1], base.get(a[2]))
                if lo - 0x100 <= b < hi:
                    print("%#x %#x %-28s r2+%#x+idx" % (fn, pc, t, b))
            continue
        if not a or not re.match(r"r\d+$", a[0]):
            continue
        d = a[0]
        if op == "addis" and a[1] == "r2":
            base[d] = int(a[2], 16) << 16
        elif op == "addi" and a[1] in base:
            base[d] = base[a[1]] + int(a[2], 16)
        elif op == "or" and len(a) == 3 and a[1] == a[2] and a[1] in base:
            base[d] = base[a[1]]
        else:
            base.pop(d, None)


if __name__ == "__main__":
    main()
