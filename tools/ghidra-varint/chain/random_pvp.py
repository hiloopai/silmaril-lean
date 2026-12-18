"""Bounded, well-typed Codec fixtures. No lifter, native engine or global RNG."""

FLAGS = ("CF", "OF", "SF", "ZF", "PF")
DEST = {1: FLAGS, 4: ("EAX", "ECX", "EDX", "R8D", "R9D"), 8: ("RAX", "RCX", "RDX", "R8", "R9")}
FAMILIES = (
    "alu",
    "compare",
    "shift",
    "extend",
    "alias",
    "pf-rsp",
    "byte",
    "word",
    "scratch",
    "taken",
    "fallthrough",
    "loop",
    "exhausted",
    "uninitialized",
    "bounds",
    "popcount",
)


def k(n, x):
    return {"k": dict(bytes=n, value=x)}


def unary(op, dst, a):
    return {"unary": dict(op=op, dst=dst, a=a)}


def binary(op, dst, a, b):
    return {"binary": dict(op="INT_" + op, dst=dst, a=a, b=b)}


def store(addr, value):
    return {"STORE_RAM": dict(addr=addr, value=value)}


def load(dst, addr):
    return {"LOAD_RAM": dict(dst=dst, addr=addr)}


def generate(rng, index):
    family = FAMILIES[index % len(FAMILIES)]
    pick = rng.choice

    def word(n):
        sign = 1 << (8 * n - 1)
        return pick((0, 1, sign - 1, sign, 2 * sign - 1, rng.getrandbits(8 * n)))

    def arg(n):
        return pick((pick(DEST[n]), k(n, word(n))))

    base = rng.randrange(256)
    layout = dict(buffer=base, result=base + 12, rsp=base + 32)
    memory = dict(base=base, bytes=[rng.randrange(256) for _ in range(32)], events=[])
    regs = {r.lower(): word(8) for r in DEST[8]}
    regs.update(rdi=base, rsi=base + 12, rsp=base + 32)
    regs.update({r: word(1) for r in ("cf", "of_", "sf", "zf", "pf")})
    pc = rng.randrange(4096)
    stride = rng.randint(1, 5)
    fuel = 8
    fault = family if family in ("exhausted", "bounds", "uninitialized") else None
    ops = []
    bodies = [ops]
    # Mix dependent operations before the family-specific suffix. Keep
    # pointer registers untouched so all access footprints are controlled.
    for _ in range(rng.randint(1, 5)):
        n = pick((1, 4, 8))
        dst = pick(DEST[n])
        ops.append(binary(pick(("ADD", "SUB", "MULT", "AND", "OR", "XOR")), dst, dst, arg(n)))

    if family == "compare":
        op = pick(("EQUAL", "NOTEQUAL", "LESS", "SLESS", "CARRY", "SCARRY", "SBORROW"))
        ops.append(binary(op, pick(FLAGS), dst, arg(n)))
    elif family == "shift":
        count = pick((0, 1, n * 8 - 1, n * 8, n * 8 + 1, 255))
        ops.append(binary(pick(("LEFT", "RIGHT")), dst, dst, k(pick((1, 4, 8)), count)))
    elif family == "extend":
        src, out = pick(((1, 4), (1, 8), (4, 8)))
        ops.append(unary(pick(("INT_SEXT", "INT_ZEXT")), pick(DEST[out]), arg(src)))
    elif family == "alias":
        full, low, byte = pick((("RAX", "EAX", "AL"), ("R8", "R8D", "R8B"), ("RDX", "EDX", "DL")))
        snap = {"u": dict(offset=8 * rng.randint(1, 8), bytes=8)}
        ops.extend(
            [
                unary("COPY", snap, full),
                unary("COPY", low, k(4, word(4))),
                unary("COPY", "R9", snap),
                store("RDI", byte),
            ]
        )
    elif family == "pf-rsp":
        ops.extend(
            [
                unary("COPY", "PF", k(1, word(1))),
                unary("COPY", "R9", "RSP"),
                unary("INT_ZEXT", "R8", "PF"),
            ]
        )
    elif family in ("byte", "word", "scratch"):
        size = 1 if family == "byte" else 8
        addr = base + {"byte": rng.randrange(9), "word": 12, "scratch": rng.randint(22, 24)}[family]
        ops.extend(
            [store(k(8, addr), arg(size)), load(pick(FLAGS), k(8, addr + rng.randrange(size)))]
        )
    elif family in ("taken", "fallthrough"):
        ops.append({"CBRANCH": dict(target=pc + 2 * stride, cond=k(1, int(family == "taken")))})
        bodies.extend(
            [[store("RDI", "AL"), {"BRANCH": dict(target=pc + 3 * stride)}], [store("RSI", "RAX")]]
        )
    elif family in ("loop", "exhausted"):
        count = rng.randint(2, 5)
        ops.append(unary("COPY", "ECX", k(4, count)))
        bodies.append(
            [
                binary("SUB", "ECX", "ECX", k(4, 1)),
                store("RDI", "CL"),
                {"CBRANCH": dict(target=pc + stride, cond="CL")},
            ]
        )
        fuel = count + (1 if fault else 2)
    elif family == "uninitialized":
        i = rng.randrange(9)
        memory["bytes"][i] = None
        ops.extend([store("RSI", "RAX"), load("PF", k(8, base + i))])
    elif family == "bounds":
        ops.extend([load("CF", "RDI"), store(k(8, base + rng.randint(2, 8)), "RAX")])
    elif family == "popcount":
        ops.append(unary("POPCOUNT", pick(FLAGS), dst))

    bodies.append(
        [load("RIP", "RSP"), binary("ADD", "RSP", "RSP", k(8, 8)), {"RETURN": dict(target="RIP")}]
    )
    program = [dict(pc=pc + i * stride, size=stride, ops=body) for i, body in enumerate(bodies)]
    return (
        family,
        dict(program=program, pc=pc, fuel=fuel, regs=regs, memory=memory, layout=layout),
        fault,
    )
