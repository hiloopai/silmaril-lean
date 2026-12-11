"""Read the checked length CFG emitted by Cases.lean. Sizes are in bytes."""

import json

REGS = {"rdi": 8, "rax": 8, "cf": 1, "of": 1, "sf": 1, "pf": 1, "zf": 1}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def uint(n, size):
    return type(n) is int and 0 <= n < 1 << (8 * size)


def widths(op, d, a, b=None):
    if b is None:
        return {
            "COPY": d == a,
            "INT_ZEXT": d > a,
            "BOOL_NEGATE": d == a == 1,
            "POPCOUNT": d == 1,
        }.get(op, False)
    if op == "INT_RIGHT":
        return d == a
    if op in ("INT_EQUAL", "INT_NOTEQUAL", "INT_SLESS", "INT_CARRY", "INT_SCARRY"):
        return d == 1 and a == b
    return op in ("INT_ADD", "INT_SUB", "INT_MULT", "INT_AND", "INT_OR") and d == a == b


def check_block(block, labels):
    pc = block["pc"]
    temps = {}

    def operand(node, write=False):
        kind, key, n = node
        require(type(n) is int and n in (1, 4, 8), f"invalid width {node}")
        if kind == "reg":
            require(REGS.get(key) == n or (key == "rax" and n == 4), f"invalid register {node}")
        elif kind == "tmp":
            require(uint(key, 8) and key % 8 == 0, f"invalid temporary {node}")
            if write:
                temps[key] = n
            else:
                require(temps.get(key) == n, f"missing or mistyped temporary {node}")
        else:
            require(kind == "imm" and not write and uint(key, n), f"invalid operand {node}")
        return n

    def edge(dst):
        require(uint(dst, 8) and dst in labels, f"unknown successor {dst}")

    require(set(block) == {"pc", "body", "exit"}, f"unexpected fields in block {pc}")
    body = block["body"]
    require(isinstance(body, list), f"invalid body at {pc}")
    for index, row in enumerate(body):
        op, dst, *args = row
        require(len(args) in (1, 2), f"bad arity at {pc}.{index}")
        sizes = [operand(a) for a in args]
        require(widths(op, operand(dst, write=True), *sizes), f"invalid {op} at {pc}.{index}")
    match block["exit"]:
        case ["return"]:
            require(not body, "expected standalone return")
        case ["jump", dst]:
            edge(dst)
        case ["branch", cond, yes, no]:
            require(operand(cond) == 1, "expected byte branch condition")
            edge(yes)
            edge(no)
        case _:
            raise ValueError(f"invalid exit at {pc}")


def validate(data):
    require(set(data) == {"regs", "blocks", "cases"}, "unexpected program fields")
    require(data["regs"] == [[reg, n] for reg, n in REGS.items()]
            and all(type(n) is int for _, n in data["regs"]), "invalid register layout")
    pcs = [b["pc"] for b in data["blocks"]]
    labels = set(pcs)
    require(pcs and pcs[0] == 0 and pcs == sorted(labels)
            and all(uint(pc, 8) for pc in pcs), "invalid labels")
    for block in data["blocks"]:
        check_block(block, labels)
    require(data["cases"], "no inputs")
    for case in data["cases"]:
        require(set(case) == {"pc", "fuel", "regs"}, "unexpected case fields")
        require(uint(case["pc"], 8) and case["pc"] in labels, "invalid start PC")
        require(uint(case["fuel"], 8), "invalid fuel")
        for v, size in zip(case["regs"], REGS.values(), strict=True):
            require(uint(v, size), f"register value {v} does not fit {size} bytes")


def load(path):
    with open(path, encoding="utf-8") as stream:
        data = json.load(stream)
    validate(data)
    return data
