"""Lower the checked codec graph to a single VeIR function."""

from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from veir.emit import Block, Value, names, types
from codec.codec_program import load


class Packet(Block):
    def ule(self, a, b):
        return self.emit("arith.cmpi", 1, a, b, properties="predicate = 7 : i64")

    def select(self, cond, yes, no):
        return self.emit("arith.select", yes.width, cond, yes, no)

    def assign(self, op, dst, a, b=None):
        match op:
            case "INT_SEXT":
                v = self.emit("arith.extsi", 8 * dst[2], a)
            case "BOOL_NEGATE":
                v = self.cmp("eq", a, self.constant(a.width, 0))
            case "BOOL_OR":
                v = self.cmp("ne", self.binop("ori", a, b), self.constant(a.width, 0))
            case "INT_XOR":
                v = self.binop("xori", a, b)
            case "INT_LESS":
                v = self.cmp("ult", a, b)
            case "INT_SBORROW":
                diff = self.binop("subi", a, b)
                signs = self.binop("andi", self.binop("xori", a, b), self.binop("xori", a, diff))
                v = self.cmp("slt", signs, self.constant(a.width, 0))
            case "INT_LEFT":
                ok = self.cmp("ult", b, self.constant(b.width, a.width))
                zero = self.constant(a.width, 0)
                amount = self.select(ok, self.resize(b, a.width), zero)
                v = self.select(ok, self.binop("shli", a, amount), zero)
            case _:
                v = self.operation(op, a, b)
        self.write(dst, v)

    def cond(self, c, yes, left, no, right):
        args = [c, *left, *right]
        self.lines.append(
            f'    "cf.cond_br"{names(args)} [^{yes}, ^{no}] '
            f'<{{operandSegmentSizes = array<i32: 1, {len(left)}, {len(right)}>}}> '
            f': {types(args)} -> ()'
        )

    def guard(self, ok, fault, addr, size):
        cont = f"valid{self.pc}_{len(self.lines)}"
        detail = [self.constant(64, fault), addr, self.constant(64, size)]
        self.cond(ok, cont, [], "pcfault", detail)
        self.lines.append(f"  ^{cont}():")

    def finish(self, args):
        self.lines.append(f'    "func.return"{names(args)} : {types(args)} -> ()')

    def entry(self, regs):
        pc, x, buf, out, rsp, base, length, data, shadow = self.regs.values()
        self.base, self.data, self.shadow = base, data, shadow

        def span(origin, n):
            start = self.resize(origin, 65)
            return start, self.binop("addi", start, n)

        # Use 65 bits for exclusive ends, including the valid end 2^64.
        self.backed = span(base, self.resize(length, 65))
        buffer = span(buf, self.constant(65, 9))
        result = span(out, self.constant(65, 8))
        top, end = span(rsp, self.constant(65, 8))
        ten = self.constant(65, 10)
        scratch = self.binop("subi", top, ten)
        self.regions = [buffer, result, (scratch, top)]
        reserved = [buffer, result, (scratch, end)]
        ok = self.ule(ten, top)
        for _, upper in reserved:
            ok = self.binop("andi", ok, self.ule(upper, self.constant(65, 2**64)))
        for (a, b), (c, d) in combinations(reserved, 2):
            separate = self.binop("ori", self.ule(b, c), self.ule(d, a))
            ok = self.binop("andi", ok, separate)
        self.guard(ok, 1, self.constant(64, 0), 0)

        get = self.cmp("eq", pc, self.constant(64, 272))
        self.return_mask = self.select(get, self.constant(64, 255), self.constant(64, 2**32 - 1))
        args = [buf, self.select(get, out, x), rsp]
        args.extend(self.constant(8 * n, 0) for _, n in regs[3:])
        self.cond(get, "pc272", args, "put", [])
        self.lines.append("  ^put():")
        self.cond(self.cmp("eq", pc, self.constant(64, 192)), "pc192", args, "pc0", args)

    def ptr(self, base, offset):
        physical = self.binop("addi", base, offset)
        v = f"%ptr{self.pc}_{len(self.lines)}"
        self.lines.append(f'    {v} = "llvm.inttoptr"({physical.name}) : (i64) -> !llvm.ptr')
        return v

    def load_byte(self, ptr):
        v = Value(f"%byte{self.pc}_{len(self.lines)}", 8)
        self.lines.append(f'    {v.name} = "llvm.load"({ptr}) : (!llvm.ptr) -> i8')
        return v

    def store(self, ptr, v):
        self.lines.append(
            f'    "llvm.store"({v.name}, {ptr}) <{{alignment = 1 : i64}}> '
            f': (i{v.width}, !llvm.ptr) -> ()'
        )

    def access(self, entry, read, addr, cell):
        size = cell[2]
        low = self.resize(addr, 65)
        high = self.binop("addi", low, self.constant(65, size))

        def inside(region):
            return self.binop("andi", self.ule(region[0], low), self.ule(high, region[1]))

        buf, out, scratch = map(inside, entry.regions)
        allowed = self.binop("ori", buf, self.binop("ori", out, scratch))
        self.guard(self.binop("andi", inside(entry.backed), allowed), 3 if read else 4, addr, size)

        offset = self.binop("subi", addr, entry.base)
        ptr, init = self.ptr(entry.data, offset), self.ptr(entry.shadow, offset)
        if read:
            present = self.cmp("ne", self.load_byte(init), self.constant(8, 0))
            self.guard(present, 2, addr, size)
            value = self.load_byte(ptr)
            self.write(cell, value)
        else:
            value = self.read(cell)
            self.store(ptr, value)
            self.store(init, self.constant(8 * size, (1 << (8 * size)) - 1))

        # A dedicated edge records one event even for an eight-byte store.
        tag = self.select(buf, self.constant(64, 0),
                          self.select(out, self.constant(64, 1), self.constant(64, 2)))
        fields = [self.constant(64, int(not read)), tag, addr,
                  self.constant(64, size), self.resize(value, 64)]
        label = f"event{self.pc}_{len(self.lines)}"
        self.lines.append(f'    "cf.br"{names(fields)} [^{label}] : {types(fields)} -> ()')
        params = ", ".join(f"%{label}_{i} : i64" for i in range(len(fields)))
        self.lines.append(f"  ^{label}({params}):")


def render(program):
    regs = program["regs"]
    entry = Packet("entry", [(s, 8) for s in
                             ("pc", "x", "buffer", "result", "rsp", "base", "length", "data", "shadow")])
    entry.entry(regs)
    fault = Packet("fault", [("code", 8), ("addr", 8), ("size", 8)])
    outputs = list(fault.regs.values()) + [fault.constant(8 * n, 0) for _, n in regs[1:]]
    fault.finish(outputs)
    sig = f"{types(entry.regs.values())} -> {types(outputs)}"
    lines = [f'"func.func"() <{{sym_name = "codec", function_type = {sig}}}> ({{', *entry.lines]
    for src in program["blocks"]:
        block = Packet(src["pc"], regs)
        for i, (op, dst, *args) in enumerate(src["body"]):
            block.lines.append(f"    // {i} {op}")
            if op == "LOAD_RAM":
                block.access(entry, True, block.read(args[0]), dst)
            elif op == "STORE_RAM":
                block.access(entry, False, block.read(dst), args[0])
            else:
                block.assign(op, dst, *map(block.read, args))
        if src["exit"] == ["return"]:
            value = block.binop("andi", block.regs["rax"], entry.return_mask)
            block.finish([block.constant(64, 0), value, *block.regs.values()])
        else:
            block.terminate(src["exit"])
        lines.extend(block.lines)
    lines.extend(fault.lines)
    lines.append("}) : () -> ()")
    return "\n".join(lines)


if __name__ == "__main__":
    print(render(load(sys.argv[1])))
