#!/usr/bin/env python3
"""Writers of the status page P = 0x64_01f1_8000 (doc/SPEC.md §5.5, the cells of the lock 0x62c4).

P's address reaches code only through the boot-fact pointer at r2 + 0x1_62d0. This lists every
store whose base register was last loaded from that pointer (`ld rX, 0x62d0(rY)`), and every call
of memcpy 0xa880 or memset 0xad20 whose r3 was formed from such a register (`addi r3, rX, off` or
`or r3, rX, rX`), with the offset, the width and whether it lies between an acquire of 0x62c4
(`addi rX, r11, 0x62c4` passed to 0x1b0) and a release (0x1e0) of the same function, in program
order. Heuristic (linear order, not paths; no copies of P's pointer kept in memory or the stack).

  python3 tests/pcensus.py
"""
import json
import os
import re

H = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
COPIES = {0xa880: "memcpy", 0xad20: "memset"}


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
        if not any(re.search(r"ld r\d+,0x62d0\(r\d+\)$", txt[pc]) for pc in body):
            continue
        lk = [pc for pc in body if target(txt[pc]) == 0x1b0
              and "0x62c4" in " ".join(txt[q] for q in body if pc - 0x20 <= q < pc)]
        rl = [pc for pc in body if target(txt[pc]) == 0x1e0]

        def locked(pc):
            return any(a < pc for a in lk) and any(pc < r for r in rl)

        preg, r3off = set(), None
        for pc in body:
            t = txt[pc]
            m = re.match(r"(st[bhwd])x? (r\d+),(-?0x[0-9a-f]+|0)\((r\d+)\)$", t)
            if m and m.group(4) in preg:
                print(f"{f:#x} {pc:#x} {m.group(1)} P+{m.group(3)} {'locked' if locked(pc) else 'NO LOCK'}")
            m = re.match(r"(addi|or) r3,(r\d+),(-?0x[0-9a-f]+|r\d+)$", t)
            if m:
                r3off = (m.group(3) if m.group(1) == "addi" else "0") if m.group(2) in preg else None
            if target(t) in COPIES and r3off is not None:
                print(f"{f:#x} {pc:#x} {COPIES[target(t)]} P+{r3off} {'locked' if locked(pc) else 'NO LOCK'}")
            # register definitions: P's pointer, or anything else (kills it)
            m = re.match(r"\w+\.? (r\d+),", t)
            if m and not re.match(r"st|cmp", t):
                d = m.group(1)
                if re.search(r"ld r\d+,0x62d0\(r\d+\)$", t):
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
