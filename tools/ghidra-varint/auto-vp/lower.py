"""Relocate Lean p-code and expand its checked scalar userops."""

REG = dict(
    zip(
        [16, 24, 32, 48, 64, 72, 80, 88, 144, 152, 160, 168, 184],
        "rax rcx rdx rsp rsi rdi r8 r9 ccOp ccDep1 ccDep2 ccNdep rip".split(),
    )
)


def const(x, n=8):
    return ("const", x, n)


def slot(o, n=8):
    return ("unique", o, n)


def size(w):
    return max(1, w // 8)


class Fault(Exception):
    pass


class Builder:
    def __init__(self, ram_id, userop):
        self.ram, self.userop = const(ram_id, 4), const(userop, 4)
        self.ops = []
        self.faults = []

    def emit(self, op, out, *args):
        self.ops.append((op, out, args))
        return out

    def calc(self, op, n, *args):
        return self.emit(op, slot(264 + 16 * len(self.ops), n), *args)

    def trap(self, f, key=None, *value):
        self.emit("CALLOTHER", None, self.userop, const(len(self.faults)), *value)
        self.faults.append([f, key])

    def guard(self, condition, name, key, v, **fields):
        self.emit("CBRANCH", None, const(2, 4), condition)
        self.trap({name: fields}, key, v)

    def flags(self, args):
        cond, op, a, b, _ = args
        c = self.calc

        def eq(x, n):
            return c("INT_EQUAL", 1, x, const(n, x[2]))

        def bit(x, n):
            return c(
                "INT_NOTEQUAL",
                1,
                c("INT_AND", x[2], x, const(1 << n, x[2])),
                const(0, x[2]),
            )

        def combine(x, y):
            return c("BOOL_OR", 1, x, y)

        zero = const(0, 1)

        def result(x, cf=zero, of=zero):
            low = x if x[2] == 1 else c("SUBPIECE", 1, x, const(0, 4))
            pf = c("BOOL_NEGATE", 1, bit(c("POPCOUNT", 1, low), 0))
            return of, cf, eq(x, 0), bit(x, 8 * x[2] - 1), pf

        cases = {
            0: [bit(a, n) for n in (11, 0, 6, 7, 2)],
            8: result(
                c("INT_SUB", 8, a, b), c("INT_LESS", 1, a, b), c("INT_SBORROW", 1, a, b)
            ),
            17: result(c("SUBPIECE", 1, a, const(0, 4))),
            19: result(c("SUBPIECE", 4, a, const(0, 4))),
            36: result(a, bit(b, 0), bit(c("INT_XOR", 8, a, b), 63)),
        }
        valid = zero
        flags = [zero] * 5
        for k, values in cases.items():
            test = eq(op, k)
            valid = combine(valid, test)
            flags = [
                combine(x, c("BOOL_AND", 1, test, y)) for x, y in zip(flags, values)
            ]
        self.guard(valid, "unsupportedFlagOp", "ccOp", op)
        self.guard(
            c("INT_LESS", 1, cond, const(12)), "unsupportedCondCode", "cond", cond
        )
        of, cf, zf, sf, pf = flags
        pair = c("INT_RIGHT", 8, cond, const(1))
        v = zero
        for k, f in enumerate([of, cf, zf, combine(cf, zf), sf, pf]):
            v = combine(v, c("BOOL_AND", 1, eq(pair, k), f))
        return c("INT_ZEXT", 8, c("BOOL_XOR", 1, v, bit(cond, 0)))

    def lower(self, block):
        pc, ops = block[:2]
        specials = block[2] if len(block) == 3 else [None] * len(ops)
        monitor = {}

        def node(x):
            if x is None:
                return None
            space, o, n = x["space"], x["offset"], size(x["bits"])
            if space == "register":
                return slot(o, n)
            if space == "unique":
                return slot(256 + 2 * o, n)
            return space, o, n

        for i, (op, special) in enumerate(zip(ops, specials, strict=True)):
            if special and "terminal" in special:
                monitor[str(len(self.ops))] = special["terminal"]["hint"]
            k, out, args = op["opcode"], node(op["out"]), list(map(node, op["inputs"]))
            if k == "CALLOTHER":
                match args[0][1]:
                    case 0:
                        self.trap(op["fault"])
                    case 1:
                        _, limit, amount = args
                        self.guard(
                            self.calc("INT_LESS", 1, amount, limit),
                            "shiftOutOfRange",
                            "amount",
                            amount,
                            width=limit[1],
                        )
                    case 2:
                        self.emit("COPY", out, self.flags(args[1:]))
                    case 3:
                        monitor[str(len(self.ops))] = "reject"
                        self.trap(special["reject"]["error"])
                    case _:
                        raise ValueError("unknown userop")
            else:
                if k in ("LOAD", "STORE"):
                    args[0] = self.ram
                # Relative branches must not span expansions.
                if k == "CBRANCH" and args[0][0] == "const":
                    if args[0][1] != 2 or ops[i + 1]["opcode"] != "COPY":
                        raise ValueError("unexpected relative branch")
                self.emit(k, out, *args)
        return dict(address=pc, ops=self.ops, faults=self.faults, monitor=monitor)
