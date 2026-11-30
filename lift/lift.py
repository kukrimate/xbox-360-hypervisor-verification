#!/usr/bin/env python3
"""
Lift hv.bin to Ghidra raw P-code and export it as JSON.

Seeds: the interrupt vectors, the syscall table targets, the far-call trampoline table and the DSI
dispatch table (all read from hv.bin), plus any extra entry points given on the command line.
Ghidra follows direct flow from the seeds; indirect flow is recorded as-is.

Output:
  data/pcode.json        raw P-code per instruction (canonical JSON: sorted keys, no whitespace)
  out/functions.json     Ghidra's function bodies               (reading aid, not committed)
  out/decomp/all.c       Ghidra's decompilation                 (reading aid, not committed; --decomp)

Requires pyghidra and a Ghidra install (GHIDRA_INSTALL_DIR); see README.md for the pinned version.
"""
import os, sys, json, struct, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
BIN = os.path.join(ROOT, "hv.bin")
DATA = os.path.join(ROOT, "data")
OUT = os.path.join(ROOT, "out")

VECTORS = [0x100, 0x200, 0x300, 0x380, 0x400, 0x480, 0x500, 0x600, 0x700,
           0x800, 0x900, 0x980, 0xc00, 0xd00, 0xf00, 0xf20, 0x1600, 0x1700, 0x1800]
SYSCALL_TABLE = 0x15fd0
NSYSCALLS = 0x78


# Callback entry points reached only through code pointers in the r2 data area (not found by Ghidra's
# direct-flow following); found in an earlier analysis of the indirect calls.  Seeds only
# decide what gets lifted: a jump to an unlifted address is a proof failure, never silently ignored.
CALLBACKS = [0x28808, 0x289a0, 0x28a78, 0x28bc8, 0x28c40, 0x28f98, 0x291a0, 0x29318,
             0x2c1d8, 0x2c268, 0x2c700]

TRAMP_TABLE = 0xae80   # u32 at 0x80 -> table of far-function offsets used by stub at 0x77c
TRAMP_N = 0x230 // 4
DSI_JTAB = 0x8c0        # 16 halfwords, DSI dispatch on EA[0:3] (bctr @0x358)


def far_targets(data):
    return [struct.unpack(">I", data[TRAMP_TABLE + 4 * i:TRAMP_TABLE + 4 * i + 4])[0]
            for i in range(TRAMP_N)]


def dsi_targets(data):
    return [struct.unpack(">H", data[DSI_JTAB + 2 * i:DSI_JTAB + 2 * i + 2])[0] for i in range(16)]


def syscall_targets(data):
    return [struct.unpack(">I", data[SYSCALL_TABLE + 4 * i:SYSCALL_TABLE + 4 * i + 4])[0]
            for i in range(NSYSCALLS)]


def write_pcode(path, insns, meta):
    """valid JSON, one entry per line: each metadata key, then one line per instruction (keyed by hex
    address, in address order), so the file can be read, grepped and diffed line by line"""
    with open(path, "w") as f:
        f.write("{\n")
        for k in sorted(meta):
            f.write("%s: %s,\n" % (json.dumps(k), json.dumps(meta[k], sort_keys=True)))
        f.write('"insns": {\n')
        f.write(",\n".join('"%#x": %s' % (a, json.dumps(insns[a], sort_keys=True)) for a in sorted(insns)))
        f.write("\n}}\n")


def main():
    import pyghidra
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    decomp = "--decomp" in sys.argv
    pyghidra.start(install_dir=os.environ.get("GHIDRA_INSTALL_DIR"))
    data = open(BIN, "rb").read()
    seeds = sorted(set(VECTORS + CALLBACKS + syscall_targets(data) + far_targets(data) + dsi_targets(data) + [int(x, 16) for x in args]))
    os.makedirs(DATA, exist_ok=True)
    os.makedirs(os.path.join(OUT, "decomp"), exist_ok=True)
    gproj = tempfile.mkdtemp(prefix="hv-gproj-")          # fresh Ghidra project: no state carried between runs
    with pyghidra.open_program(BIN, project_location=gproj, project_name="hv",
                               language="PowerPC:BE:64:CELLBE", analyze=False,
                               loader="ghidra.app.util.opinion.BinaryLoader") as api:
        from ghidra.app.cmd.disassemble import DisassembleCommand
        from ghidra.app.cmd.function import CreateFunctionCmd
        from ghidra.program.model.pcode import PcodeOp
        from ghidra.app.decompiler import DecompInterface
        from ghidra.util.task import ConsoleTaskMonitor
        prog = api.getCurrentProgram()
        mon = ConsoleTaskMonitor()
        space = prog.getAddressFactory().getDefaultAddressSpace()
        A = lambda x: space.getAddress(x)
        tx = prog.startTransaction("lift")
        mem = prog.getMemory()
        for b in mem.getBlocks():
            b.setExecute(True); b.setWrite(True); b.setRead(True)
        for s in seeds:
            DisassembleCommand(A(s), None, True).applyTo(prog, mon)
        # functions: seeds + call targets
        listing = prog.getListing()
        calltargets = set(seeds)
        for ins in listing.getInstructions(True):
            ft = ins.getFlowType()
            if ft.isCall():
                for f in ins.getFlows():
                    calltargets.add(f.getOffset())
        for t in sorted(calltargets):
            if listing.getInstructionAt(A(t)) is None:
                DisassembleCommand(A(t), None, True).applyTo(prog, mon)
        # second pass for newly found calls
        for ins in listing.getInstructions(True):
            if ins.getFlowType().isCall():
                for f in ins.getFlows():
                    calltargets.add(f.getOffset())
        for t in sorted(calltargets):
            if listing.getInstructionAt(A(t)) is None:
                DisassembleCommand(A(t), None, True).applyTo(prog, mon)
            if prog.getFunctionManager().getFunctionAt(A(t)) is None:
                CreateFunctionCmd(A(t)).applyTo(prog, mon)
        prog.endTransaction(tx, True)

        lang = prog.getLanguage()
        regs = {}
        for r in lang.getRegisters():
            regs[str(r.getName())] = [int(r.getOffset()), int(r.getMinimumByteSize())]

        def vn(v):
            if v is None:
                return None
            return [str(v.getAddress().getAddressSpace().getName()), int(v.getOffset()), int(v.getSize())]

        userops = [str(lang.getUserDefinedOpName(i)) for i in range(lang.getNumberOfUserDefinedOpNames())]
        insns = {}
        for ins in listing.getInstructions(True):
            a = ins.getAddress().getOffset()
            ops = []
            for op in ins.getPcode():
                ops.append([str(op.getMnemonic()), vn(op.getOutput()),
                            [vn(op.getInput(i)) for i in range(op.getNumInputs())]])
            insns[a] = {
                "txt": str(ins),
                "len": int(ins.getLength()),
                "flow": str(ins.getFlowType()),
                "flows": [int(f.getOffset()) for f in ins.getFlows()],
                "fall": (int(ins.getFallThrough().getOffset()) if ins.getFallThrough() else None),
                "pcode": ops,
            }
        funcs = {}
        for f in prog.getFunctionManager().getFunctions(True):
            body = [[int(r.getMinAddress().getOffset()), int(r.getMaxAddress().getOffset())]
                    for r in f.getBody()]
            funcs[int(f.getEntryPoint().getOffset())] = {"name": str(f.getName()), "body": body}
        write_pcode(os.path.join(DATA, "pcode.json"), insns,
                    {"regs": regs, "userops": userops, "seeds": seeds, "syscalls": syscall_targets(data),
                     "far": far_targets(data), "dsi": dsi_targets(data)})
        json.dump(funcs, open(os.path.join(OUT, "functions.json"), "w"), indent=1)
        print("instructions:", len(insns), "functions:", len(funcs))
        if not decomp:
            return

        di = DecompInterface()
        di.openProgram(prog)
        with open(os.path.join(OUT, "decomp", "all.c"), "w") as fo:
            for f in prog.getFunctionManager().getFunctions(True):
                r = di.decompileFunction(f, 60, mon)
                fo.write("// ===== %s @ 0x%x\n" % (f.getName(), f.getEntryPoint().getOffset()))
                if r and r.decompileCompleted():
                    fo.write(str(r.getDecompiledFunction().getC()))
                else:
                    fo.write("// decompile failed\n")
                fo.write("\n")


if __name__ == "__main__":
    main()
