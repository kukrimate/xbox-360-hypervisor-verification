#!/usr/bin/env python3
"""Writers of the status page P = 0x64_01f1_8000 (doc/SPEC.md §5.5, the cells of the lock 0x62c4).

P's address reaches code only through two boot-fact pointers: r2 + 0x1_62d0 (written by P's
initializer `0x2e120`) and r2 + 0x1_6320 (written by `0x2dbd8`; found 2026-12-06), both on the boot
path. This lists every store whose base register was last loaded from one of them (`ld rX,
0x62d0(rY)` or `0x6320`), indexed ones as P+idx, and every call of memcpy 0xa880 or memset 0xad20
whose r3 was formed from such a register (`addi r3, rX, off`, `or r3, rX, rX` or `add r3, rA, rX`),
with the offset, the width and the locks 0x62c4 / 0x62f8 it lies between an acquire (`addi rX,
r11, OFF` passed to 0x1b0) and a release (0x1e0) of in the same function, in program order.
Heuristic (linear order, not paths; no further copies of P's pointer in memory or the stack).

  python3 tests/pcensus.py
"""
import json
import os
import re

H = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
COPIES = {0xa880: "memcpy", 0xad20: "memset"}
PTR = r"ld r\d+,0x(62d0|6320)\(r\d+\)$"


def main():
    insns = json.load(open(os.path.join(H, "data", "pcode.json")))["insns"]
    pcs = sorted(int(k, 16) for k in insns)
    txt = {pc: insns[hex(pc)]["txt"] for pc in pcs}
    starts = [pc for pc in pcs if txt[pc].startswith("mfspr r12,LR")]

    def target(t):
        m = re.match(r"bla? (0x[0-9a-f]+)$", t)
        return int(m.group(1), 16) if m else None

    for i, f in enumerate(starts):
        end = starts[i + 1] if i + 1 < len(starts) else f + 0x1000
        body = [pc for pc in pcs if f <= pc < end]
        if not any(re.search(PTR, txt[pc]) for pc in body):
            continue
        lk = {o: [pc for pc in body if target(txt[pc]) == 0x1b0
                  and o in " ".join(txt[q] for q in body if pc - 0x20 <= q < pc)]
              for o in ("0x62c4", "0x62f8")}
        rl = [pc for pc in body if target(txt[pc]) == 0x1e0]

        def locked(pc):
            held = [o for o in lk if any(a < pc for a in lk[o]) and any(pc < r for r in rl)]
            return "under " + " ".join(held) if held else "NO LOCK"

        preg, r3off = set(), None
        for pc in body:
            t = txt[pc]
            m = re.match(r"(st[bhwd])x? (r\d+),(-?0x[0-9a-f]+|0)\((r\d+)\)$", t)
            if m and m.group(4) in preg:
                print(f"{f:#x} {pc:#x} {m.group(1)} P+{m.group(3)} {locked(pc)}")
            m = re.match(r"(st[bhwd])x (r\d+),(r\d+),(r\d+)$", t)
            if m and (m.group(3) in preg or m.group(4) in preg):
                print(f"{f:#x} {pc:#x} {m.group(1)}x P+idx {locked(pc)}")
            m = re.match(r"(addi|or|add) r3,(r\d+),(-?0x[0-9a-f]+|r\d+)$", t)
            if m:
                if m.group(1) == "add":
                    r3off = "idx" if preg & {m.group(2), m.group(3)} else None
                else:
                    r3off = (m.group(3) if m.group(1) == "addi" else "0") if m.group(2) in preg else None
            if target(t) in COPIES and r3off is not None:
                print(f"{f:#x} {pc:#x} {COPIES[target(t)]} P+{r3off} {locked(pc)}")
            # register definitions: P's pointer, or anything else (kills it)
            m = re.match(r"\w+\.? (r\d+),", t)
            if m and not re.match(r"st|cmp", t):
                d = m.group(1)
                if re.search(PTR, t):
                    preg.add(d)
                else:
                    preg.discard(d)
                if d == "r3":
                    pass
            if target(t) is not None:
                preg -= {"r0", "r3", "r4", "r5", "r6", "r7", "r8", "r9", "r10", "r11", "r12"}
                r3off = None


if __name__ == "__main__":
    main()
