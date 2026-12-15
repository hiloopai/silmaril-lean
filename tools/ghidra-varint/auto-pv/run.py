"""Concrete runner for the emitted flat VEX subset and Codec memory ABI."""
import argparse
import copy
import json
import operator
from pathlib import Path
import subprocess

from irsb import E, S, FLAGS, REGS, MASK, Fault, lower

OPS = dict(Add64=operator.add, Sub64=operator.sub, Mul64=operator.mul,
           And64=operator.and_, Or64=operator.or_, Xor64=operator.xor,
           Shr64=operator.rshift, Shl64=operator.lshift,
           CmpLT64U=operator.lt, CmpEQ64=operator.eq, CmpNE64=operator.ne)
CAST = {"64to8": 255, "8Uto64": 255, "1Uto64": 1}


def access(layout, memory, addr, size, value=None):
    kind = "load" if value is None else "store"
    start = addr - memory["base"]
    data = memory["bytes"]
    bounds = Fault({"bounds": dict(kind=kind, addr=addr, size=size)})
    if start < 0 or start + size > len(data):
        raise bounds
    for tag, lo, hi in [
        ("buffer", layout["buffer"], layout["buffer"] + 9),
        ("result", layout["result"], layout["result"] + 8),
        ("scratch", max(0, layout["rsp"] - 10), layout["rsp"]),
    ]:
        if lo <= addr and addr + size <= hi:
            break
    else:
        raise bounds
    if kind == "load":
        value = data[start]
        if value is None:
            raise Fault({"uninitialized": {"addr": addr}})
    else:
        data[start:start+size] = value.to_bytes(size, "little")
    memory["events"].append(dict(kind=kind, tag=tag, addr=addr, size=size, value=value))
    return value


def step(b, regs, layout, memory):
    env = {}

    def read(e):
        if isinstance(e, E.Const):
            return e.con.value
        if isinstance(e, E.RdTmp):
            return env[e.tmp]
        if isinstance(e, E.Get):
            return regs[e.offset]
        if isinstance(e, E.Load):
            return access(layout, memory, read(e.addr), 1)
        if isinstance(e, E.ITE):
            return read(e.iftrue if read(e.cond) else e.iffalse)
        if isinstance(e, E.Unop):
            return read(e.args[0]) & CAST[e.op[4:]]
        if isinstance(e, E.Binop):
            return OPS[e.op[4:]](*map(read, e.args)) & MASK
        raise ValueError(e)

    for s in b.statements:
        if isinstance(s, S.IMark):
            continue
        if isinstance(s, S.WrTmp):
            env[s.tmp] = read(s.data)
        elif isinstance(s, S.Put):
            regs[s.offset] = read(s.data)
        elif isinstance(s, S.Store):
            access(layout, memory, read(s.addr), s.data.result_size(b.tyenv)//8, read(s.data))
        elif isinstance(s, S.Exit):
            if read(s.guard):
                return s.dst.value
        else:
            raise ValueError(s)
    return read(b.next)


def execute(code, labels, addr, regs, memory, layout, fuel):
    for r, x in regs.items():
        if not 0 <= x <= (255 if r in FLAGS else MASK):
            raise ValueError("outside native register profile: " + r)
    guest = {REGS[r]: x for r, x in regs.items()}
    memory = copy.deepcopy(memory)
    for _ in range(fuel):
        if addr not in code:
            return {"error": "badPC"}
        try:
            addr = step(code[addr], guest, layout, memory)
        except Fault as f:
            return {"error": f.args[0]}
        dest = labels[addr]
        if dest == "done":
            return dict(regs={r: guest[off] for r, off in REGS.items()}, memory=memory)
        if isinstance(dest, str):
            return {"error": dest}
    return {"error": "exhausted"}


def unique(pairs):
    d = dict(pairs)
    if len(d) != len(pairs):
        raise ValueError("duplicate JSON key")
    return d


def compare(q, generated):
    code, labels, entry = lower(generated["blocks"], q["pc"])
    result = execute(code, labels, entry, q["regs"], q["memory"], q["layout"], q["fuel"])
    if result != generated["expected"]:
        raise ValueError(f"VEX {result} differs from Lean {generated['expected']}")
    return dict(entry=entry, labels=labels, irsbs={a: str(b) for a, b in code.items()},
                blocks=generated["blocks"], result=result)


def reject_number(text):
    raise ValueError("expected integer JSON number: " + text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    q = json.loads(args.input.read_text(), object_pairs_hook=unique,
                   parse_float=reject_number, parse_constant=reject_number)
    driver = Path(__file__).with_name("Export.lean")
    generated = subprocess.check_output(["lean", "-DwarningAsError=true", "--run", driver],
                                        input=json.dumps(q, allow_nan=False), text=True)
    print(json.dumps(compare(q, json.loads(generated)), indent=2))


if __name__ == "__main__":
    main()
