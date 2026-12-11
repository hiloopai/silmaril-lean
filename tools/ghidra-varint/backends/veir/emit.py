#!/usr/bin/env python3
"""Render the checked instruction CFG as generic MLIR for VeIR."""

from dataclasses import dataclass
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from program import load


@dataclass(frozen=True)
class Value:
    name: str
    width: int


def types(values):
    return "(" + ", ".join(f"i{v.width}" for v in values) + ")"


def names(values):
    return "(" + ", ".join(v.name for v in values) + ")"


class Block:
    """Registers flow through block arguments. Unique cells name local SSA values."""

    def __init__(self, pc, regs):
        self.pc = pc
        self.regs = {name: Value(f"%r{pc}_{name}", 8 * n) for name, n in regs}
        self.temps = {}
        self.constants = {}
        args = ", ".join(f"{v.name} : i{v.width}" for v in self.regs.values())
        self.lines = [f"  ^pc{pc}({args}):"]

    def emit(self, opcode, width, *args, properties=""):
        v = Value(f"%v{self.pc}_{len(self.lines)}", width)
        props = f" <{{{properties}}}>" if properties else ""
        self.lines.append(
            f'    {v.name} = "{opcode}"{names(args)}{props} : {types(args)} -> i{width}'
        )
        return v

    def constant(self, width, value):
        key = width, value
        if key not in self.constants:
            self.constants[key] = self.emit(
                "arith.constant", width, properties=f"value = {value} : i{width}"
            )
        return self.constants[key]

    def resize(self, v, width):
        if v.width == width:
            return v
        op = "arith.extui" if v.width < width else "arith.trunci"
        return self.emit(op, width, v)

    def binop(self, op, a, b):
        return self.emit("arith." + op, a.width, a, b)

    def cmp(self, predicate, a, b):
        code = {"eq": 0, "ne": 1, "slt": 2, "ult": 6}[predicate]
        return self.emit("arith.cmpi", 1, a, b, properties=f"predicate = {code} : i64")

    def read(self, node):
        space, key, n = node
        if space == "reg":
            return self.resize(self.regs[key], 8 * n)
        if space == "tmp":
            return self.temps[key]
        if space == "imm":
            return self.constant(8 * n, key)
        raise ValueError(f"unsupported source {node}")

    def write(self, node, v):
        space, key, n = node
        v = self.resize(v, 8 * n)
        if space == "tmp":
            self.temps[key] = v
        elif space == "reg":
            old = self.regs[key]
            if old.width > v.width:
                mask = self.constant(old.width, (1 << old.width) - (1 << v.width))
                hi = self.binop("andi", old, mask)
                v = self.binop("ori", hi, self.resize(v, old.width))
            self.regs[key] = v
        else:
            raise ValueError(f"unsupported destination {node}")

    def operation(self, opcode, a, b=None):
        match opcode:
            case "COPY" | "INT_ZEXT":
                return a  # write resizes to the destination width
            case "BOOL_NEGATE":
                return self.binop("xori", a, self.constant(a.width, 1))
            case "POPCOUNT":
                return self.emit("llvm.intr.ctpop", a.width, a)
            case "INT_ADD" | "INT_SUB" | "INT_MULT" | "INT_AND" | "INT_OR":
                op = {"INT_ADD": "addi", "INT_SUB": "subi", "INT_MULT": "muli",
                      "INT_AND": "andi", "INT_OR": "ori"}[opcode]
                return self.binop(op, a, b)
            case "INT_EQUAL" | "INT_NOTEQUAL" | "INT_SLESS":
                pred = {"INT_EQUAL": "eq", "INT_NOTEQUAL": "ne", "INT_SLESS": "slt"}[opcode]
                return self.cmp(pred, a, b)
            case "INT_CARRY":
                return self.cmp("ult", self.binop("addi", a, b), a)
            case "INT_SCARRY":
                total = self.binop("addi", a, b)
                # Overflow changes the sign relative to both operands.
                diff = self.binop("andi", self.binop("xori", a, total),
                                  self.binop("xori", b, total))
                return self.cmp("slt", diff, self.constant(a.width, 0))
            case "INT_RIGHT":
                # Compare before narrowing the shift count. Keep shrui itself poison-free.
                ok = self.cmp("ult", b, self.constant(b.width, a.width))
                zero = self.constant(a.width, 0)
                amount = self.emit("arith.select", a.width, ok, self.resize(b, a.width), zero)
                shifted = self.binop("shrui", a, amount)
                return self.emit("arith.select", a.width, ok, shifted, zero)
            case _:
                raise ValueError(f"unsupported opcode {opcode}")

    def terminate(self, tail):
        args = list(self.regs.values())
        match tail:
            case ["return"]:
                op = f'"func.return"{names(args)}'
            case ["jump", target]:
                op = f'"cf.br"{names(args)} [^pc{target}]'
            case ["branch", cond, yes, no]:
                c = self.read(cond)
                take = self.cmp("ne", c, self.constant(c.width, 0))
                count = len(args)
                args = [take] + args + args
                op = (f'"cf.cond_br"{names(args)} [^pc{yes}, ^pc{no}] '
                      f'<{{operandSegmentSizes = array<i32: 1, {count}, {count}>}}>')
            case _:
                raise ValueError(f"unsupported exit {tail}")
        self.lines.append(f"    {op} : {types(args)} -> ()")


def render(program):
    regs = program["regs"]
    signature = "(" + ", ".join(f"i{8 * n}" for _, n in regs) + ")"
    lines = [f'"func.func"() <{{sym_name = "pcode", function_type = {signature} -> {signature}}}> ({{']
    for src in program["blocks"]:
        block = Block(src["pc"], regs)
        for index, (op, dst, *operands) in enumerate(src["body"]):
            block.lines.append(f"    // {index} {op}")
            block.write(dst, block.operation(op, *map(block.read, operands)))
        block.terminate(src["exit"])
        lines.extend(block.lines)
    lines.append("}) : () -> ()")
    return "\n".join(lines)


if __name__ == "__main__":
    print(render(load(sys.argv[1])))
