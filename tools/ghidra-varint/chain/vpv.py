"""Trusted AutoVP materialized p-code to flat AMD64 VEX, executed by angr."""

import argparse
from copy import deepcopy
import json
from pathlib import Path
import sys

import angr
import pyvex

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "auto-pv"), str(ROOT / "auto-vp")]
from irsb import ARCH, Builder, C, E, MASK, S, k
from angr_engine import concrete
from lower import REG
from run import unique, reject_number

# Ghidra 12.0 x86:LE:64:default IDs in the materialized artifact.
RAM = ["const", 433, 4]
FAULT = ["const", 1756, 4]
ARG = ARCH.registers["r10"][0]
RIP = ARCH.registers["r15"][0]
PRIVATE = 0x100000
PORT = 0x80000


def require(condition, message):
    if not condition:
        raise ValueError(message)


def word(x):
    require(type(x) is int and 0 <= x <= MASK, "expected unsigned word")
    return x


def guest(off):
    return RIP if off == 184 else off


def node(v):
    space, offset, n = v
    word(offset)
    require(type(n) is int and n in (1, 4, 8), f"unsupported size {n}")
    if space == "const":
        require(offset < 1 << (8 * n), "oversized constant")
    elif space == "unique":
        require(
            offset in REG or (256 <= offset <= MASK - PRIVATE - 8 and offset % 8 == 0),
            f"unsupported unique slot {offset}",
        )
    else:
        require(space == "ram" and n == 8, "invalid space or target width")
    return space, offset, n


class Segment(Builder):
    def widen(self, x, n):
        return x if n == 8 else self.op(f"{8*n}Uto64", x)

    def narrow(self, x, n):
        return x if n == 8 else self.op(f"64to{8*n}", x)

    def read(self, v):
        space, off, n = node(v)
        if space == "const":
            return k(off)
        require(space == "unique", "RAM target used as value")
        ty = f"Ity_I{8*n}"
        e = E.Get(guest(off), ty) if off in REG else E.Load("Iend_LE", ty, k(PRIVATE + off))
        return self.widen(self.bind(e), n)

    def write(self, v, x):
        space, off, n = node(v)
        require(space == "unique", "expected unique destination")
        data = self.narrow(x, n)
        self.code.append(
            S.Put(data, guest(off)) if off in REG else S.Store(k(PRIVATE + off), data, "Iend_LE")
        )

    def scalar(self, name, dst, args):
        d = node(dst)[2]
        a, *rest = args
        n = node(a)[2]
        x = self.read(a)
        if not rest:
            shapes = {
                "COPY": d == n,
                "INT_NEGATE": d == n,
                "INT_ZEXT": d >= n,
                "INT_SEXT": d > n,
                "POPCOUNT": d == 1,
                "BOOL_NEGATE": d == n == 1,
            }
            require(shapes.get(name), f"unsupported unary {name}/{d}/{n}")
            if name == "INT_NEGATE":
                return self.mask(self.op("Not64", x), n)
            return self.unary(name, d, n, x)
        (b,) = rest
        m = node(b)[2]
        if name == "SUBPIECE":
            require(b == ["const", 0, 4] and d <= n, "unexpected SUBPIECE")
            return self.mask(x, d)
        y = self.read(b)
        if name in ("BOOL_AND", "BOOL_XOR", "BOOL_OR"):
            require(d == n == m == 1, "expected Boolean bytes")
            x = self.boolean("CmpNE64", x, k(0))
            y = self.boolean("CmpNE64", y, k(0))
            return self.binary("INT_" + name[5:], n, x, y)
        if name in (
            "INT_LESS",
            "INT_SLESS",
            "INT_LESSEQUAL",
            "INT_EQUAL",
            "INT_NOTEQUAL",
            "INT_SBORROW",
        ):
            require(d == 1 and n == m, "comparison width mismatch")
            if name == "INT_LESSEQUAL":
                return self.boolean("CmpLE64U", x, y)
        elif name in ("INT_LEFT", "INT_RIGHT"):
            require(d == n, "shift width mismatch")
        else:
            require(
                name in ("INT_ADD", "INT_SUB", "INT_MULT", "INT_AND", "INT_OR", "INT_XOR")
                and d == n == m,
                f"unsupported binary {name}/{d}/{n}/{m}",
            )
        return self.binary(name, n, x, y)

    def memory(self, name, dst, args, calls):
        space, addr, *tail = args
        require(space == RAM and node(addr)[2] == 8, "invalid RAM operand")
        self.code.append(S.Put(self.read(addr), ARG))
        if name == "LOAD":
            n = node(dst)[2]
            require(not tail and (n == 1 or calls and n == 8), "invalid LOAD")
            x = self.bind(E.Load("Iend_LE", f"Ity_I{8*n}", k(PORT)))
            self.write(dst, self.widen(x, n))
        else:
            (value,) = tail
            n = node(value)[2]
            require(dst is None and n in (1, 8), "invalid STORE")
            self.code.append(S.Store(k(PORT), self.narrow(self.read(value), n), "Iend_LE"))

    def finish(self, dest):
        b = pyvex.IRSB.empty_block(
            ARCH,
            self.addr,
            statements=self.code,
            nxt=k(dest),
            tyenv=self.types,
            jumpkind="Ijk_Boring",
        )
        require(b.typecheck(), "IRSB failed typecheck")
        return b


class Program:
    def __init__(self, blocks, calls):
        self.entries = {}
        self.labels = {}
        self.code = {}
        self.calls = calls
        for b in blocks:
            self.compile(b)

    def label(self, **fields):
        addr = 0x1000 + len(self.labels)
        self.labels[addr] = fields
        return addr

    def terminal(self, seg, name, args, hint):
        (v,) = args
        space, off, n = node(v)
        require(n == 8, "invalid transfer width")
        if name in ("CALL", "BRANCH"):
            require(space == "ram", "expected absolute RAM target")
            target = k(off)
        else:
            require(
                space == "unique" or name == "RETURN" and space == "const",
                "expected indirect operand",
            )
            target = seg.read(v)
        if name in ("CALL", "CALLIND"):
            require(
                self.calls
                and isinstance(hint, dict)
                and set(hint) == {"call"}
                and set(hint["call"]) == {"resume"},
                "invalid call monitor",
            )
        elif name == "RETURN":
            require(hint == ("ret" if self.calls else None), "invalid return monitor")
            if not self.calls:
                require(v == ["const", 0, 8], "invalid abstract return")
                return self.label(kind="done")
        else:
            require(hint == ("jump" if self.calls else None), "invalid jump monitor")
        seg.code.append(S.Put(target, RIP))
        return self.label(kind="transfer", hint=hint)

    def compile(self, block):
        pc, ops = block["address"], block["ops"]
        monitor = dict(block["monitor"])
        # Only forward skip-one edges occur in the materialized profile.
        starts = {0}
        skipped = set()
        for i, (name, _, args) in enumerate(ops):
            if name != "CBRANCH":
                continue
            # angr can evaluate an infeasible fallthrough before pruning it.
            # Keep all subsequent effects behind a separate successors call.
            require(i + 1 < len(ops), "missing conditional fallthrough")
            starts.add(i + 1)
            if args[0][0] == "const":
                require(
                    args[0] == ["const", 2, 4]
                    and i + 2 < len(ops)
                    and ops[i + 1][0] in ("COPY", "CALLOTHER"),
                    "invalid local edge",
                )
                skipped.add(i + 1)
                starts.add(i + 2)
        local = {i: self.label(kind="segment", pc=pc, index=i) for i in sorted(starts)}
        self.entries.setdefault(pc, []).append(local[0])
        seg = None
        defined = {}
        for i, (name, dst, args) in enumerate(ops):
            if i in local:
                if seg is not None:
                    self.code[seg.addr] = seg.finish(local[i])
                seg = Segment(local[i], None)
            require(seg is not None, "unexpected operations after terminal")
            for v in args:
                space, off, n = node(v)
                if space == "unique" and off not in REG:
                    require(defined.get(off, 0) >= n, f"undefined unique {off} at {pc}:{i}")
            if dst is not None:
                space, off, n = node(dst)
                # A skipped COPY cannot establish a new definite definition.
                if space == "unique" and off not in REG and i not in skipped:
                    defined[off] = max(defined.get(off, 0), n)
            hint = monitor.pop(str(i), None)
            if name in ("CALL", "CALLIND", "RETURN", "BRANCH", "BRANCHIND"):
                require(dst is None, "transfer has output")
                dest = self.terminal(seg, name, args, hint)
            elif name == "CALLOTHER":
                user, index, *values = args
                require(
                    dst is None
                    and user == FAULT
                    and node(index)[0::2] == ("const", 8)
                    and (hint is None or self.calls and hint == "reject"),
                    "unknown fault userop or monitor",
                )
                f, key = block["faults"][index[1]]
                require(len(values) == int(key is not None), "invalid fault payload")
                if values:
                    seg.code.append(S.Put(seg.read(values[0]), ARG))
                dest = self.label(kind="fault", fault=f, key=key, reject=hint == "reject")
            else:
                require(hint is None, "unexpected monitor")
                if name == "CBRANCH":
                    t, guard = args
                    require(dst is None and node(guard)[2] == 1, "invalid CBRANCH")
                    space, target, _ = node(t)
                    require(space in ("ram", "const"), "invalid branch target")
                    taken = (
                        local[i + 2] if space == "const" else self.label(kind="taken", pc=target)
                    )
                    test = seg.op("CmpNE64", seg.read(guard), k(0))
                    seg.code.append(S.Exit(test, C.U64(taken), "Ijk_Boring", ARCH.ip_offset))
                elif name in ("LOAD", "STORE"):
                    seg.memory(name, dst, args, self.calls)
                else:
                    seg.write(dst, seg.scalar(name, dst, args))
                continue
            self.code[seg.addr] = seg.finish(dest)
            seg = None
        require(ops and seg is None and not monitor, "missing terminal or invalid monitor index")


class MemoryFault(Exception):
    pass


def memory_port(state, layout, memory):
    """One staged RAM access. Private unique-space traffic is never observed."""
    regions = [
        ("buffer", layout["buffer"], layout["buffer"] + 9),
        ("result", layout["result"], layout["result"] + 8),
        ("scratch", max(0, layout["rsp"] - 10), layout["rsp"]),
    ]

    def access(s, kind, size):
        addr = concrete(s.regs.r10)
        start = addr - memory["base"]
        tag = next((t for t, lo, hi in regions if lo <= addr and addr + size <= hi), None)
        if tag is None or start < 0 or start + size > len(memory["bytes"]):
            raise MemoryFault({"bounds": dict(kind=kind, addr=addr, size=size)})
        if kind == "load":
            data = memory["bytes"][start : start + size]
            if None in data:
                raise MemoryFault({"uninitialized": {"addr": addr + data.index(None)}})
            s.memory.store(PORT, bytes(data), inspect=False)
            value = int.from_bytes(bytes(data), "little")
        else:
            value = concrete(s.inspect.mem_write_expr)
            memory["bytes"][start : start + size] = value.to_bytes(size, "little")
        memory["events"].append(dict(kind=kind, tag=tag, addr=addr, size=size, value=value))

    def load(s):
        if concrete(s.inspect.mem_read_address) == PORT:
            access(s, "load", concrete(s.inspect.mem_read_length))

    def store(s):
        if concrete(s.inspect.mem_write_address) == PORT:
            access(s, "store", s.inspect.mem_write_expr.size() // 8)

    def loaded(s):
        if concrete(s.inspect.mem_read_address) == PORT:
            require(
                concrete(s.inspect.mem_read_expr) == memory["events"][-1]["value"],
                "staged RAM load mismatch",
            )

    def stored(s):
        if concrete(s.inspect.mem_write_address) == PORT:
            e = memory["events"][-1]
            actual = s.memory.load(PORT, e["size"], endness="Iend_LE", inspect=False)
            require(concrete(actual) == e["value"], "staged RAM store mismatch")

    state.inspect.b("mem_read", when=angr.BP_AFTER, action=loaded)
    state.inspect.b("mem_write", when=angr.BP_AFTER, action=stored)
    state.inspect.b("mem_read", when=angr.BP_BEFORE, action=load)
    state.inspect.b("mem_write", when=angr.BP_BEFORE, action=store)


def valid_layout(l):
    areas = sorted([(l["buffer"], 9), (l["result"], 8), (l["rsp"] - 10, 18)])
    return (
        areas[0][0] >= 0
        and sum(areas[-1]) <= 2**64
        and all(a + n <= b for (a, n), (b, _) in zip(areas, areas[1:]))
    )


def execute(p, q, trace):
    project = angr.load_shellcode(b"\x90", arch="amd64", load_address=0x1000)
    state = project.factory.blank_state(addr=0x1000, remove_options=angr.options.resilience)
    for off, key in REG.items():
        state.registers.store(guest(off), word(q["guest"][key]), size=8)
    expected = list(q.get("expected", []))
    memory = deepcopy(q["state"])
    memory_port(state, q["layout"], memory)

    def done():
        g = {key: concrete(state.registers.load(guest(off), 8)) for off, key in REG.items()}
        return {"ok": dict(guest=g, memory=memory, expected=expected) if p.calls else [g, memory]}

    def fault(f):
        return {"error": {"vex": {"fault": f}} if p.calls else f}

    if p.calls and not expected:
        return done()
    pc = q["guest"]["rip"] if p.calls else q["pc"]
    for _ in range(q["fuel"]):
        entries = p.entries.get(pc)
        if not entries:
            return {"error": {"missingPC" if p.calls else "badPC": {"pc": pc}}}
        if p.calls:
            if len(entries) != 1:
                return {"error": {"duplicatePC": {"pc": pc}}}
            if not valid_layout(q["layout"]):
                return {"error": "metadata"}
        addr = entries[0]
        state.regs.ip = addr
        while addr in p.code:
            block = p.code[addr]
            trace.append(addr)
            try:
                succ = project.factory.successors(state, irsb=block)
            except MemoryFault as exc:
                return fault({"mem": {"f": exc.args[0]}})
            require(
                succ.artifacts.get("irsb") is block
                and not succ.unconstrained_successors
                and len(succ.flat_successors) == 1,
                "expected concrete supplied IRSB",
            )
            state = succ.flat_successors[0]
            addr = concrete(state.regs.ip)
        edge = p.labels[addr]
        if edge["kind"] == "done":
            return done()
        if edge["kind"] == "fault":
            f = deepcopy(edge["fault"])
            if edge["key"] is not None:
                next(iter(f.values()))[edge["key"]] = concrete(state.regs.r10)
            return {"error": f} if edge["reject"] else fault(f)
        if edge["kind"] == "taken":
            state.regs.r15 = edge["pc"]
        pc = concrete(state.regs.r15)
        hint = edge.get("hint")
        if hint == "ret":
            want = expected.pop(0)
            if want != pc:
                return {"error": {"mismatch": dict(expected=want, actual=pc)}}
            if not expected:
                return done()
        elif isinstance(hint, dict):
            resume = hint["call"]["resume"]
            if not 0 <= resume <= MASK:
                return {"error": "metadata"}
            expected.insert(0, resume)
    return fault("exhausted")


def chain(artifact):
    require(angr.__version__ == pyvex.__version__ == "9.2.179", "expected angr/PyVEX 9.2.179")
    q = artifact["context"]
    p = Program(artifact["program"], "expected" in q)
    trace = []
    result = execute(p, q, trace)
    return dict(
        result=result, labels=p.labels, trace=trace, irsbs={a: str(b) for a, b in p.code.items()}
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("emitted", type=Path)
    parser.add_argument("chained", type=Path)
    parser.add_argument("--require-success", action="store_true")
    args = parser.parse_args()
    artifact = json.loads(
        args.emitted.read_text(),
        object_pairs_hook=unique,
        parse_float=reject_number,
        parse_constant=reject_number,
    )
    out = chain(artifact)
    args.chained.write_text(json.dumps(out, indent=2) + "\n")
    if args.require_success:
        if "error" in out["result"]:
            parser.exit(1, "modeled fault: " + json.dumps(out["result"]["error"]) + "\n")
        if not out["trace"]:
            parser.exit(1, "empty continuation stack: no blocks executed\n")


if __name__ == "__main__":
    main()
