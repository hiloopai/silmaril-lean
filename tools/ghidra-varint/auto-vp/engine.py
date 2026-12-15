import os
from pathlib import Path

import jpype as j

home = Path(os.environ["GHIDRA_HOME"]).resolve()
j.startJVM(
    "-Djava.awt.headless=true",
    classpath=list(map(str, (home / "Ghidra").rglob("*.jar"))),
)
G = j.JPackage("ghidra")
config = G.framework.ApplicationConfiguration()
config.setInitializeLogging(False)
G.framework.Application.initializeApplication(
    G.GhidraApplicationLayout(j.java.io.File(str(home))), config
)
lang = G.program.util.DefaultLanguageService.getLanguageService().getLanguage(
    G.program.model.lang.LanguageID("x86:LE:64:default")
)
factory = lang.getAddressFactory()
ram = factory.getDefaultAddressSpace()
P = G.program.model.pcode.PcodeOp
V = G.program.model.pcode.Varnode
E = getattr(G.pcode, "exec")

from lower import REG, Fault, slot
from copy import deepcopy

MASK = (1 << 64) - 1
userop = lang.getNumberOfUserDefinedOpNames()


def address(space, n):
    return space.getAddress(j.JLong((n + 2**63) % 2**64 - 2**63))


def node(x):
    if x is None:
        return None
    space, offset, size = x
    return V(address(factory.getAddressSpace(space), offset), size)


def materialize(b):
    ops = j.java.util.ArrayList()
    for i, (name, out, args) in enumerate(b["ops"]):
        ops.add(
            P(
                address(ram, b["address"]),
                i,
                getattr(P, name),
                j.JArray(V)(list(map(node, args))),
                node(out),
            )
        )
    return ops


def valid_layout(l):
    areas = sorted([(l["buffer"], 9), (l["result"], 8), (l["rsp"] - 10, 18)])
    return (
        areas[0][0] >= 0
        and sum(areas[-1]) <= 2**64
        and all(a + n <= b for (a, n), (b, _) in zip(areas, areas[1:]))
    )


def check_monitor(block, calls):
    """Catch inconsistent transfers in trusted compiler output."""
    remaining = dict(block.get("monitor", {}))
    for i, (opcode, _, _) in enumerate(block["ops"]):
        hint = remaining.pop(str(i), None)
        if opcode in ("CALL", "CALLIND"):
            ok = calls and isinstance(hint, dict) and set(hint) == {"call"}
        elif calls and opcode in ("BRANCH", "BRANCHIND"):
            ok = hint == "jump"
        elif calls and opcode == "RETURN":
            ok = hint == "ret"
        else:
            ok = hint is None or (calls and opcode == "CALLOTHER" and hint == "reject")
        if not ok:
            raise ValueError(
                f"block {block['address']}, op {i}: incompatible {opcode} monitor {hint!r}"
            )
    if remaining:
        raise ValueError("monitor index outside block")


def execute(program, request):
    """Replay trusted generated artifacts only. Regenerate from source to validate."""
    calls = "expected" in request
    expected = list(request.get("expected", []))

    def fault(f):
        return {"error": {"vex": {"fault": f}} if calls else f}

    blocks = {}
    for b in program:
        check_monitor(b, calls)
        blocks.setdefault(b["address"], []).append(
            (materialize(b), b["faults"], b.get("monitor", {}))
        )
    state = E.BytesPcodeExecutorState(lang, E.PcodeStateCallbacks.NONE)
    reason = E.PcodeExecutorStatePiece.Reason.EXECUTE_READ
    engine = E.PcodeExecutor(lang, E.BytesPcodeArithmetic.LITTLE_ENDIAN, state, reason)

    def read(v):
        return int.from_bytes(bytes(state.getVar(v, reason)), "little")

    def write(v, n):
        state.setVar(v, j.JArray(j.JByte)(n.to_bytes(v.getSize(), "little")))

    for o, key in REG.items():
        write(node(slot(o)), request["guest"][key])
    s = deepcopy(request["state"])
    l = request["layout"]
    pc = request["guest"]["rip"] if calls else request["pc"]

    def done():
        g = {key: read(node(slot(o))) for o, key in REG.items()}
        return {"ok": dict(guest=g, memory=s, expected=expected) if calls else [g, s]}

    if calls and not expected:
        return done()

    def access(op):
        load = op.getOpcode() == P.LOAD
        kind = "load" if load else "store"
        addr = read(op.getInput(1))
        n = op.getOutput().getSize() if load else op.getInput(2).getSize()
        i = addr - s["base"]
        regions = [
            ("buffer", l["buffer"], l["buffer"] + 9),
            ("result", l["result"], l["result"] + 8),
            ("scratch", max(0, l["rsp"] - 10), l["rsp"]),
        ]
        tag = next((k for k, a, b in regions if a <= addr and addr + n <= b), None)
        if tag is None or i < 0 or i + n > len(s["bytes"]):
            raise Fault({"mem": {"f": {"bounds": dict(kind=kind, addr=addr, size=n)}}})
        if load:
            data = s["bytes"][i : i + n]
            if None in data:
                raise Fault(
                    {"mem": {"f": {"uninitialized": {"addr": addr + data.index(None)}}}}
                )
            write(node(("ram", addr, n)), int.from_bytes(bytes(data), "little"))
        physical = addr
        if addr + n > 2**64:
            # An invalid layout may still admit a store straddling 2^64.
            # RAM is staged per access, so use a contiguous scratch address.
            physical = 0
            staged = P(
                op.getSeqnum(),
                P.STORE,
                j.JArray(V)([op.getInput(0), node(("const", 0, 8)), op.getInput(2)]),
                None,
            )
            engine.stepOp(staged, frame, None)
            engine.skip(frame)
        else:
            engine.step(frame, None)
        v = read(op.getOutput() if load else node(("ram", physical, n)))
        if not load:
            s["bytes"][i : i + n] = v.to_bytes(n, "little")
        s["events"].append(dict(kind=kind, tag=tag, addr=addr, size=n, value=v))

    for _ in range(request["fuel"]):
        if pc not in blocks:
            return {"error": {"missingPC" if calls else "badPC": {"pc": pc}}}
        if calls:
            if len(blocks[pc]) != 1:
                return {"error": {"duplicatePC": {"pc": pc}}}
            if not valid_layout(l):
                return {"error": "metadata"}
        ops, faults, monitor = blocks[pc][0]
        frame = engine.begin(ops, j.java.util.Map.of(j.JInt(userop), "auto_vp_fault"))
        while not frame.isFinished():
            op = ops.get(frame.index())
            hint = monitor.get(str(frame.index()))
            code = op.getOpcode()
            if code == P.CALLOTHER:
                f, key = deepcopy(faults[read(op.getInput(1))])
                if key:
                    next(iter(f.values()))[key] = read(op.getInput(2))
                return {"error": f} if hint == "reject" else fault(f)
            if code in (P.LOAD, P.STORE):
                try:
                    access(op)
                except Fault as f:
                    return fault(f.args[0])
            else:
                engine.step(frame, None)
            if code == P.RETURN and not calls:
                return done()
        if not frame.isBranch():
            raise ValueError("missing terminator")
        pc = read(V(lang.getProgramCounter().getAddress(), 8))
        write(node(slot(184)), pc)
        if calls:
            if hint == "ret":
                want = expected.pop(0)
                if want != pc:
                    return {"error": {"mismatch": {"expected": want, "actual": pc}}}
                if not expected:
                    return done()
            elif isinstance(hint, dict):
                resume = hint["call"]["resume"]
                if resume > MASK:
                    return {"error": "metadata"}
                expected.insert(0, resume)
            elif hint != "jump" and code != P.CBRANCH:
                raise ValueError("missing terminal monitor")
    return fault("exhausted")
