"""Optional concrete execution of the emitted IRSBs by angr's VEX engine."""
import copy

import angr

from irsb import Fault, REGS


def concrete(x):
    if isinstance(x, int):
        return x
    if x.symbolic:
        raise ValueError("unexpected symbolic value in concrete VEX execution")
    return x.concrete_value


def execute(code, labels, entry, q, access):
    if angr.__version__ != "9.2.179":
        raise ValueError("angr==9.2.179 required")
    # The project provides AMD64 state infrastructure only. Never lift this byte.
    project = angr.load_shellcode(b"\x90", arch="amd64", load_address=entry)
    state = project.factory.blank_state(addr=entry, remove_options=angr.options.resilience)
    for r, off in REGS.items():
        state.registers.store(off, q["regs"][r], size=8)

    m = copy.deepcopy(q["memory"])
    if m["base"] + len(m["bytes"]) > 2**64:
        raise ValueError("angr requires nonwrapping 64-bit backing memory")
    for i, byte in enumerate(m["bytes"]):
        if byte is not None:
            state.memory.store(m["base"] + i, bytes([byte]))

    def load(s):
        addr = concrete(s.inspect.mem_read_address)
        if concrete(s.inspect.mem_read_length) != 1:
            raise ValueError("unexpected VEX load width")
        access(q["layout"], m, addr, 1)

    def loaded(s):
        if concrete(s.inspect.mem_read_expr) != m["events"][-1]["value"]:
            raise ValueError("angr load differs from Codec backing")

    def store(s):
        addr = concrete(s.inspect.mem_write_address)
        expr = s.inspect.mem_write_expr
        size = expr.size() // 8
        if size not in (1, 8):
            raise ValueError("unexpected VEX store width")
        access(q["layout"], m, addr, size, concrete(expr))

    state.inspect.b("mem_read", when=angr.BP_BEFORE, action=load)
    state.inspect.b("mem_read", when=angr.BP_AFTER, action=loaded)
    state.inspect.b("mem_write", when=angr.BP_BEFORE, action=store)
    for _ in range(q["fuel"]):
        block = code.get(concrete(state.regs.ip))
        if block is None:
            return {"error": "badPC"}
        try:
            successors = project.factory.successors(state, irsb=block)
        except Fault as exc:
            return {"error": exc.args[0]}
        if (successors.artifacts.get("irsb") is not block or
                successors.unconstrained_successors or len(successors.flat_successors) != 1):
            raise ValueError("expected one concrete successor of the supplied IRSB")
        state = successors.flat_successors[0]
        dest = labels[concrete(state.regs.ip)]
        if dest == "done":
            regs = {r: concrete(state.registers.load(off, 8)) for r, off in REGS.items()}
            for i, byte in enumerate(m["bytes"]):
                if byte is not None:
                    actual = state.memory.load(m["base"] + i, 1, inspect=False)
                    if concrete(actual) != byte:
                        raise ValueError("angr final memory differs from Codec backing")
            return dict(regs=regs, memory=m)
        if isinstance(dest, str):
            return {"error": dest}
    return {"error": "exhausted"}
