"""Compare Codec/Fixture.lean with the raw SLEIGH lift of the pinned .text."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

import pypcode

HERE = Path(__file__).resolve().parent
FIXTURE = HERE.parents[2] / "Silmaril/Machine/Ghidra/Varint/Codec/Fixture.lean"
RAW_SHA256 = "160d859e26b32a4ae9ccad2024703abcbcb25391b0a8a1f2ba99cc16c58fed81"
SLA_SHA256 = "4d3ebe1ebf0b127dc5bd187979824b850fc94081e6660021e2bda834e7400504"
PSPEC_SHA256 = "3c3dab75a2ac0b98b0552856f690e613d661e0df7cf94d6252e5604d9821629f"
REGISTERS = {
    "RAX": (0, 8), "EAX": (0, 4), "AL": (0, 1),
    "RCX": (8, 8), "ECX": (8, 4), "CL": (8, 1),
    "RDX": (0x10, 8), "EDX": (0x10, 4), "DL": (0x10, 1),
    "RSI": (0x30, 8), "ESI": (0x30, 4), "SIL": (0x30, 1),
    "RSP": (0x20, 8), "RDI": (0x38, 8),
    "R8": (0x80, 8), "R8D": (0x80, 4), "R8B": (0x80, 1),
    "R9": (0x88, 8), "R9D": (0x88, 4), "RIP": (0x288, 8),
    "CF": (0x200, 1), "PF": (0x202, 1), "ZF": (0x206, 1),
    "SF": (0x207, 1), "OF": (0x20B, 1),
}
UNARY = {"COPY", "INT_ZEXT", "INT_SEXT", "BOOL_NEGATE", "POPCOUNT"}
BINARY = {
    "INT_ADD", "INT_SUB", "INT_MULT", "INT_LEFT", "INT_RIGHT", "INT_AND",
    "INT_OR", "INT_XOR", "INT_EQUAL", "INT_NOTEQUAL", "INT_LESS", "INT_SLESS",
    "INT_CARRY", "INT_SCARRY", "INT_SBORROW", "BOOL_OR",
}


def var(v):
    space = v.space.name
    if v.size not in (1, 4, 8):
        raise ValueError(f"unsupported varnode size {v.size}")
    if space == "const" and v.offset < (1 << (8 * v.size)):
        value = str(v.offset) if v.offset < 256 else hex(v.offset)
        return f"(.k {v.size} {value})"
    if space == "unique" and v.offset % 8 == 0:
        return f"(.u {v.offset:#x} {v.size})"
    if space == "register":
        name = v.getRegisterName()
        if REGISTERS.get(name) == (v.offset, v.size):
            return f".{name}"
    raise ValueError(f"unexpected varnode {space}[{v.offset:#x}] of size {v.size}")


def ram(space, addr):
    # The LOAD/STORE space ID is process-specific. Resolve it before serializing.
    if (space.space.name != "const" or space.size != 8
            or space.getSpaceFromConst().name != "ram" or addr.size != 8):
        raise ValueError("expected a 64-bit RAM address")
    return var(addr)


def operation(op):
    name, dst = op.opcode.name, op.output
    if dst is None:
        if name in ("BRANCH", "CBRANCH"):
            target, *cond = op.inputs
            if target.space.name == "ram" and target.size == 8:
                if name == "BRANCH" and not cond:
                    return f".BRANCH {target.offset}"
                if name == "CBRANCH" and len(cond) == 1:
                    return f".CBRANCH {target.offset} {var(cond[0])}"
        if name == "STORE":
            space, addr, value = op.inputs
            return f".STORE_RAM {ram(space, addr)} {var(value)}"
        if name == "RETURN":
            addr, = op.inputs
            return f".RETURN {var(addr)}"
    elif dst.space.name in {"register", "unique"}:
        if name == "LOAD":
            space, addr = op.inputs
            return f".LOAD_RAM {var(dst)} {ram(space, addr)}"
        if name in UNARY:
            a, = op.inputs
            return f".unary .{name} {var(dst)} {var(a)}"
        if name in BINARY:
            a, b = op.inputs
            return f".binary .{name} {var(dst)} {var(a)} {var(b)}"
    raise ValueError(f"unexpected operation {op}")


def packets():
    data = bytes.fromhex((HERE / "codec.hex").read_text(encoding="ascii"))
    if len(data) != 784 or sha256(data).hexdigest() != RAW_SHA256:
        raise ValueError("codec.hex does not match the pinned SQLite functions")
    if pypcode.__version__ != "3.3.3":
        raise ValueError("pypcode==3.3.3 required")
    lang = pypcode.ArchLanguage.from_id("x86:LE:64:default")
    if sha256(Path(lang.slafile_path).read_bytes()).hexdigest() != SLA_SHA256:
        raise ValueError("unexpected x86-64.sla hash")
    if sha256(Path(lang.pspec_path).read_bytes()).hexdigest() != PSPEC_SHA256:
        raise ValueError("unexpected x86-64.pspec hash")
    ctx = pypcode.Context(lang)
    result = []
    pc = 0
    for op in ctx.translate(data, base_address=0).ops:
        if op.opcode.name == "IMARK":
            span, = op.inputs
            if (op.output is not None or span.space.name != "ram"
                    or span.offset != pc or not 1 <= span.size <= 15):
                raise ValueError(f"invalid IMARK at {pc}")
            result.append((pc, span.size, []))
            pc += span.size
        else:
            result[-1][2].append(operation(op))
    if pc != len(data) or len(result) != 194 or sum(len(ops) for _, _, ops in result) != 1994:
        raise ValueError("expected 194 IMARKs covering all 784 bytes and 1994 operations")
    return [(pc, size, tuple(ops)) for pc, size, ops in result]


def literal(ops):
    return "[\n  " + ",\n  ".join(ops) + "\n]" if ops else "[]"


def render():
    blocks = ["""module

public import Silmaril.Machine.Ghidra.Varint.Codec.PCode

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.Codec

-- Generated by tools/ghidra-varint/codec/regenerate.py from codec.hex."""]
    code = packets()
    names = {}
    for pc, _, ops in code:
        names.setdefault(ops, pc)
    # Many packets share the exact flag computations after their first three
    # ops. Share literal tails via list cons, keeping every operation in order.
    counts = Counter(ops[3:] for ops in names if len(ops) >= 9)
    tails = {}
    for ops, pc in names.items():
        tail = ops[3:]
        if counts[tail] > 1:
            if tail not in tails:
                tails[tail] = f"tail{pc}"
                blocks.append(f"def {tails[tail]} : List Op := {literal(tail)}")
            body = "\n  " + " ::\n  ".join((*ops[:3], tails[tail]))
        else:
            body = " " + literal(ops)
        blocks.append(f"def ops{pc} : List Op :={body}")
    rows = [f"⟨{pc}, {size}, ops{names[ops]}⟩" for pc, size, ops in code]
    blocks.append("def code : List Instr := " + literal(rows))
    blocks.append("end Silmaril.Machine.Ghidra.Varint.Codec\n")
    return "\n\n".join(blocks).encode("utf-8")


if __name__ == "__main__":
    if len(sys.argv) != 1:
        sys.exit("regenerate.py takes no arguments")
    if render() != FIXTURE.read_bytes():
        sys.exit("Fixture.lean differs from the pinned SLEIGH translation")
