"""Translate trusted AutoPV IRSBs to runnable Ghidra p-code."""

import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "auto-vp"), str(ROOT / "auto-pv")]
import engine
from lower import Builder, REG, const, slot
from irsb import ARCH, E, S, FLAGS, REGS, MASK
from pvp_listing import BINARY, UNARY, read_block

# Reuse the engine's persistent unique slots. Codec RSP is immutable.
CARRIERS = dict(cf="ccOp", of_="ccDep1", sf="ccDep2", zf="ccNdep", pf="rsp")
NAMES = {r: CARRIERS.get(r, r) for r in REGS if r != "rsp"}
OFFSETS = {v: k for k, v in REG.items()}
SLOTS = {REGS[r]: slot(OFFSETS[name]) for r, name in NAMES.items()}
FAULTS = {"badWidth", "badOperand", "undefinedTemp", "unsupported"}
CONTEXT = ("regs", "memory", "pc", "fuel", "layout")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def natural(x):
    return type(x) is int and x >= 0


def compile_block(b, labels, rsp):
    require(
        b.arch == ARCH and b.jumpkind == "Ijk_Boring" and b.offsIP == ARCH.ip_offset,
        "invalid IRSB header",
    )
    mark, *stmts = b.statements
    require(
        isinstance(mark, S.IMark)
        and (mark.addr, mark.len, mark.delta) == (b.addr, 1, 0),
        "invalid mark",
    )
    gen = Builder(engine.ram.getSpaceID(), engine.userop)
    temps = {}

    def operand(e, bits):
        if isinstance(e, E.Const) and bits in (8, 64):
            require(
                e.con.type == f"Ity_I{bits}" and 0 <= e.con.value < 2**bits,
                "invalid constant",
            )
            return const(e.con.value, bits // 8)
        if isinstance(e, E.RdTmp) and e.tmp in temps:
            width, node = temps[e.tmp]
            require(width == bits, "temporary type mismatch")
            return node
        raise ValueError(f"expected flat I{bits} operand: {e}")

    def expression(e):
        if isinstance(e, E.Get) and e.ty == "Ity_I64":
            src = const(rsp) if e.offset == REGS["rsp"] else SLOTS[e.offset]
            return 64, gen.calc("COPY", 8, src)
        if isinstance(e, E.Load) and e.end == "Iend_LE" and e.ty == "Ity_I8":
            return 8, gen.calc("LOAD", 1, gen.ram, operand(e.addr, 64))
        if isinstance(e, E.ITE):
            guard = operand(e.cond, 1)
            v = gen.calc("COPY", 8, operand(e.iftrue, 64))
            gen.emit("CBRANCH", None, const(2, 4), guard)
            gen.emit("COPY", v, operand(e.iffalse, 64))
            return 64, v
        if isinstance(e, E.Binop) and e.op.startswith("Iop_"):
            name = e.op[4:]
            left, right = e.args
            bits = 1 if name.startswith("Cmp") else 64
            rhs = 8 if name in ("Shl64", "Shr64") else 64
            return bits, gen.calc(
                BINARY[name],
                1 if bits == 1 else 8,
                operand(left, 64),
                operand(right, rhs),
            )
        if isinstance(e, E.Unop) and e.op.startswith("Iop_"):
            name = e.op[4:]
            (src,) = e.args
            inputs = [operand(src, {"1Uto64": 1, "8Uto64": 8}.get(name, 64))]
            if name == "64to8":
                return 8, gen.calc("SUBPIECE", 1, *inputs, const(0, 4))
            return 64, gen.calc(UNARY[name], 8, *inputs)
        raise ValueError(f"unsupported expression {e}")

    for s in stmts:
        if isinstance(s, S.WrTmp):
            bits, v = expression(s.data)
            require(
                s.tmp == len(temps) and b.tyenv.types[s.tmp] == f"Ity_I{bits}",
                "invalid SSA definition",
            )
            temps[s.tmp] = (bits, v)
        elif isinstance(s, S.Put):
            gen.emit("COPY", SLOTS[s.offset], operand(s.data, 64))
        elif isinstance(s, S.Store) and s.end == "Iend_LE":
            bits = s.data.result_size(b.tyenv)
            require(bits in (8, 64), "invalid store width")
            gen.emit("STORE", None, gen.ram, operand(s.addr, 64), operand(s.data, bits))
        elif isinstance(s, S.Exit):
            require(
                s.jk == "Ijk_Boring"
                and s.offsIP == ARCH.ip_offset
                and s.dst.type == "Ity_I64"
                and natural(labels[s.dst.value]),
                "invalid side exit",
            )
            gen.emit("CBRANCH", None, ("ram", s.dst.value, 8), operand(s.guard, 1))
        else:
            raise ValueError(f"unsupported statement {s}")
    require(len(temps) == len(b.tyenv.types), "incomplete SSA table")
    require(isinstance(b.next, E.Const), "expected constant next")
    target = operand(b.next, 64)[1]
    dest = labels[target]
    if dest == "done":
        gen.emit("RETURN", None, const(target))
    elif dest in FAULTS:
        gen.trap(dest)
    else:
        gen.emit("BRANCH", None, ("ram", target, 8))
    return dict(address=b.addr, ops=gen.ops, faults=gen.faults)


def chain(code, labels, entry, context):
    """Consume materialized AutoPV IRSBs, relocation map and initial state only."""
    q = {k: context[k] for k in CONTEXT}
    require(
        natural(q["fuel"]) and natural(q["pc"]) and labels[entry] == q["pc"],
        "invalid entry or fuel",
    )
    require(len(set(labels.values())) == len(labels), "duplicate relocation")
    for a, dest in labels.items():
        require(
            natural(a)
            and a <= MASK
            and (natural(dest) or dest in FAULTS or dest == "done"),
            "invalid label",
        )
    regs = q["regs"]
    require(
        set(regs) == set(REGS)
        and all(
            natural(x) and x <= (255 if r in FLAGS else MASK) for r, x in regs.items()
        ),
        "invalid initial register profile",
    )
    m = q["memory"]
    require(
        natural(m["base"])
        and all(x is None or natural(x) and x <= 255 for x in m["bytes"])
        and all(natural(q["layout"][k]) for k in ("buffer", "result", "rsp")),
        "invalid memory profile",
    )
    program = []
    for a, b in code.items():
        require(b.addr == a and natural(labels[a]), "invalid code address")
        program.append(compile_block(b, labels, regs["rsp"]))
    guest = {name: regs[r] for r, name in NAMES.items()} | dict(rip=entry)
    host = dict(guest=guest, state=m, layout=q["layout"], fuel=q["fuel"], pc=entry)
    actual = engine.execute(program, host)
    if "error" in actual:
        f = actual["error"]
        if isinstance(f, dict):
            f = "badPC" if "badPC" in f else f["mem"]["f"]
        result = dict(error=f)
    else:
        g, memory = actual["ok"]
        result = dict(
            regs={r: g[name] for r, name in NAMES.items()} | dict(rsp=regs["rsp"]),
            memory=memory,
        )
    return dict(program=program, context=host, labels=labels, result=result)


def saved(emitted, context):
    def addresses(table):
        require(all(str(int(k)) == k for k in table), "noncanonical address")
        return {int(k): v for k, v in table.items()}

    code = {a: read_block(a, s) for a, s in addresses(emitted["irsbs"]).items()}
    return chain(code, addresses(emitted["labels"]), emitted["entry"], context)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("emitted", type=Path)
    p.add_argument("chained", type=Path)
    p.add_argument(
        "--context",
        type=Path,
        help="initial regs, memory, pc, fuel and layout; defaults to emitted.request",
    )
    p.add_argument(
        "--require-success", action="store_true", help="exit 1 on modeled faults"
    )
    args = p.parse_args()

    def unique(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), "duplicate JSON key")
        return obj

    def read(path):
        return json.loads(path.read_text(), object_pairs_hook=unique)

    emitted = read(args.emitted)
    context = read(args.context) if args.context else emitted.get("request")
    if context is None:
        p.error("supply --context when request is absent")
    out = saved(emitted, context)
    args.chained.write_text(json.dumps(out, indent=2) + "\n")
    if "error" in out["result"]:
        print(
            "AutoPV execution fault: " + json.dumps(out["result"]["error"]),
            file=sys.stderr,
        )
        return int(args.require_success)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
