"""Symbolic interpreter for the two pinned, typed SQLite p-code lifts."""

import z3 as z

X = z.BitVec("x", 64)
ENTRY_PC = {"put": 192, "helper": 0, "get": 272, "length": 0}
LENGTH_FUEL, CODEC_FUEL = 32, 133
IMAGE_SIZE = 80
BUFFER, RESULT, RSP = 16, 32, 64
SCRATCH = RSP - 10
REGIONS = [("buffer", BUFFER, 9), ("result", RESULT, 8), ("scratch", SCRATCH, 10)]
ALIASES = {
    "EAX": ("RAX", 32), "AL": ("RAX", 8),
    "ECX": ("RCX", 32), "CL": ("RCX", 8),
    "EDX": ("RDX", 32), "DL": ("RDX", 8),
    "ESI": ("RSI", 32), "SIL": ("RSI", 8),
    "R8D": ("R8", 32), "R8B": ("R8", 8), "R9D": ("R9", 32),
}
RETURN = [
    ["LOAD_RAM", "RIP", "RSP"],
    ["INT_ADD", "RSP", "RSP", ["k", 8, 8]],
    ["RETURN", "RIP"],
]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def bv(n, bits):
    require(0 <= n < 2**bits, f"constant {n} out of range for {bits} bits")
    return z.BitVecVal(n, bits)


def low(x, bits):
    return z.Extract(bits - 1, 0, x)


def byte(x, i):
    return z.Extract(8 * i + 7, 8 * i, x)


def flag(b):
    return z.If(b, bv(1, 8), bv(0, 8))


def unary(op, bits, a, length):
    match op:
        case "COPY":
            return a
        case "INT_ZEXT" | "INT_SEXT":
            require(bits > a.size(), op)
            extend = z.ZeroExt if op == "INT_ZEXT" else z.SignExt
            return extend(bits - a.size(), a)
        case "BOOL_NEGATE":
            require(a.size() == 8, op)
            # Length and codec have separate Lean definitions of this operation.
            return a ^ 1 if length else flag(a == 0)
        case "POPCOUNT":
            return sum(z.ZeroExt(7, z.Extract(i, i, a)) for i in range(a.size()))
        case _:
            raise ValueError(op)


def binary(op, a, b):
    if op in ("INT_LEFT", "INT_RIGHT"):
        # A wider count must not wrap to a small shift. Widen both operands.
        w = max(a.size(), b.size())
        x, y = z.ZeroExt(w - a.size(), a), z.ZeroExt(w - b.size(), b)
        return low(x << y if op == "INT_LEFT" else z.LShR(x, y), a.size())
    require(a.size() == b.size(), op)
    match op:
        case "INT_ADD":
            return a + b
        case "INT_SUB":
            return a - b
        case "INT_MULT":
            return a * b
        case "INT_AND":
            return a & b
        case "INT_OR":
            return a | b
        case "INT_XOR":
            return a ^ b
        case "INT_EQUAL":
            return flag(a == b)
        case "INT_NOTEQUAL":
            return flag(a != b)
        case "INT_LESS":
            return flag(z.ULT(a, b))
        case "INT_SLESS":
            return flag(a < b)
        case "INT_CARRY":
            return flag(z.ULT(a + b, a))
        case "INT_SCARRY":
            return flag(z.SignExt(1, a + b) != z.SignExt(1, a) + z.SignExt(1, b))
        case "INT_SBORROW":
            return flag(z.SignExt(1, a - b) != z.SignExt(1, a) - z.SignExt(1, b))
        case "BOOL_OR":
            require(a.size() == 8, op)
            return flag(z.Or(a != 0, b != 0))
        case _:
            raise ValueError(op)


def witness(x):
    m = z.Model()
    m.update_value(X, bv(x, 64))
    return m


class Walk:
    def __init__(self, seed):
        self.seed = witness(seed)
        self.guards = []
        self.addresses = []
        self.cells = [None] * IMAGE_SIZE
        self.events = []

    def snapshot(self):
        return {"base": 0, "bytes": self.cells.copy(), "events": self.events.copy()}

    def bits(self, node):
        if isinstance(node, list):
            space, n, i = node
            require(n in (1, 4, 8) and space in ("k", "u"), node)
            require(space != "u" or (i >= 0 and i % 8 == 0), node)
            return 8 * n
        if node in ALIASES:
            return ALIASES[node][1]
        return self.regs[node].size()

    def read(self, node):
        bits = self.bits(node)
        if isinstance(node, list):
            space, _, i = node
            if space == "k":
                return bv(i, bits)
            value = self.temps[i]
            require(value.size() == bits, node)
            return value
        if node in ALIASES:
            return low(self.regs[ALIASES[node][0]], bits)
        return self.regs[node]

    def write(self, node, value):
        require(value.size() == self.bits(node), f"bad width at {node}")
        value = z.simplify(value)
        if isinstance(node, list):
            require(node[0] == "u", node)
            self.temps[node[2]] = value
        elif node in ALIASES:
            reg, bits = ALIASES[node]
            require(bits == 32, node)
            self.regs[reg] = z.Concat(z.Extract(63, 32, self.regs[reg]), value)
        else:
            require(node != "RSP", node)
            self.regs[node] = value

    def access(self, addr_node, value=None):
        expr = self.read(addr_node)
        require(expr.size() == 64, addr_node)
        addr = self.seed.eval(expr).as_long()
        self.addresses.append(expr == addr)
        size = 1 if value is None else value.size() // 8
        require(size in (1, 8) and addr + size <= len(self.cells), (addr, size))
        tags = [tag for tag, base, n in REGIONS if base <= addr and addr + size <= base + n]
        require(len(tags) == 1, f"invalid access at {addr} of size {size}")
        if value is None:
            kind = "load"
            value = self.cells[addr]
            require(value is not None, f"uninitialized read at {addr}")
        else:
            kind = "store"
            for i in range(size):
                self.cells[addr + i] = byte(value, i)
        self.events.append([kind, tags[0], addr, size, value])
        return value

    def run(self, packets, entry):
        length = entry == "length"
        pc = ENTRY_PC[entry]
        fuel = LENGTH_FUEL if length else CODEC_FUEL
        self.regs = {r: bv(0, 8) for r in ("CF", "OF", "SF", "ZF", "PF")}
        self.regs.update(RAX=bv(0, 64), RDI=X)
        if not length:
            self.regs.update({r: bv(0, 64) for r in ("RCX", "RDX", "R8", "R9")})
            self.regs.update(RDI=bv(BUFFER, 64), RSP=bv(RSP, 64),
                             RSI=bv(RESULT, 64) if entry == "get" else X)
        for _ in range(fuel):
            size, ops = packets[pc]
            self.temps = {}
            if ops == RETURN:
                return low(self.regs["RAX"], 8 if entry == "get" else 32)
            pc += size
            for i, op in enumerate(ops):
                match op:
                    case ["CBRANCH", target, src]:
                        require(i + 1 == len(ops) and self.bits(src) == 8, op)
                        v = self.read(src)
                        taken = self.seed.eval(v).as_long() != 0
                        self.guards.append(v != 0 if taken else v == 0)
                        if taken:
                            pc = target
                    case ["BRANCH", target]:
                        require(not length and i + 1 == len(ops), op)
                        pc = target
                    case ["LOAD_RAM", dst, addr]:
                        require(not length and self.bits(dst) == 8, op)
                        self.write(dst, self.access(addr))
                    case ["STORE_RAM", addr, src]:
                        require(not length, op)
                        self.access(addr, self.read(src))
                    case [name, dst, a]:
                        self.write(dst, unary(name, self.bits(dst), self.read(a), length))
                    case [name, dst, a, b]:
                        self.write(dst, binary(name, self.read(a), self.read(b)))
                    case _:
                        raise ValueError(op)
        raise ValueError(f"{entry} exhausted fuel at PC {pc}")

    def replay(self, codec, length, helper):
        put = self.run(codec, "helper" if helper else "put")
        after_put = self.snapshot()
        get = self.run(codec, "get")
        count = self.run(length, "length")
        return {"returns": [put, get, count], "put": after_put, "final": self.snapshot()}
