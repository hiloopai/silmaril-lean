"""Bounded, typed AutoVP requests. Only the supplied RNG chooses case data."""

import json
from pathlib import Path

# Reuse the audited abstract RET suffix and initial request schema.
EXAMPLE = (Path(__file__).resolve().parents[1] / "auto-vp" / "example.json").read_text()
FAMILIES = (
    "scalar",
    "complement",
    "flags",
    "select",
    "overlap",
    "loop",
    "exhaustion",
    "first-fault",
    "skip-store",
    "do-store",
    "skip-load",
    "do-load",
    "call",
    "indirect-call",
    "return-mismatch",
    "word-load",
)


def const(x, width=64):
    return dict(const=dict(width=width, value=x))


def get(offset, width=64):
    return dict(get=dict(offset=offset, width=width))


def op(name, *args):
    return dict(op=dict(name="Iop_" + name, args=list(args)))


def put(offset, value):
    return dict(put=dict(offset=offset, value=value))


def load(addr, width=8):
    return dict(load=dict(endian="le", width=width, addr=const(addr)))


def store(addr, value):
    return dict(store=dict(endian="le", addr=const(addr), value=value))


def branch(guard, target):
    return dict(exit=dict(guard=guard, target=target, jumpKind="Ijk_Boring", ipOffset=184))


def edge(rng, width):
    sign = 1 << (width - 1)
    return rng.choice([0, 1, sign - 1, sign, 2 * sign - 1, rng.getrandbits(width)])


def scalar(rng):
    w = rng.choice((8, 32, 64))
    x = get(rng.choice((16, 24, 32, 80)), w)
    name = rng.choice(("Add", "Sub", "Mul", "And", "Or", "Xor", "Shl", "Shr"))
    if name in ("Shl", "Shr"):
        y = const(rng.choice((0, w - 1, rng.randrange(w))), 8)
    else:
        y = const(edge(rng, w), w)
    value = op(name + str(w), x, y)
    if w != 64:
        value = op(f"{w}{rng.choice('SU')}to64", value)
    return put(rng.choice((16, 24, 32, 80)), value)


def generate(rng, index):
    family = FAMILIES[index % len(FAMILIES)]
    q = json.loads(EXAMPLE)
    g = q["guest"]
    for reg in ("rax", "rcx", "rdx", "r8"):
        g[reg] = edge(rng, 64)
    g.update(rsp=64, rdi=16, rsi=32)
    data = [rng.randrange(256) for _ in range(48)]
    q.update(state=dict(base=16, bytes=data, events=[]), fuel=2)
    body = [scalar(rng) for _ in range(rng.randint(1, 4))]
    head, ret = q["blocks"]
    head.update(types=[], statements=body, next=const(1))
    addr = rng.randrange(16, 25)
    fault = None

    if family == "complement":
        body.insert(rng.randrange(len(body) + 1), put(16, op("Not64", get(16))))
    elif family == "flags":
        args = [
            const(rng.randrange(12)),
            const(rng.choice((0, 8, 17, 19, 36))),
            get(16),
            get(24),
            const(0),
        ]
        body.append(
            put(32, dict(ccall=dict(callee="amd64g_calculate_condition", retWidth=64, args=args)))
        )
    elif family == "select":
        cmp = rng.choice(("CmpLT64S", "CmpLT64U", "CmpEQ64"))
        choice = dict(ite=dict(cond=op(cmp, get(16), get(24)), ifTrue=load(addr), ifFalse=load(32)))
        body.append(put(16, op("8Uto64", choice)))
    elif family == "overlap":
        start = rng.choice((16, 17, 32, 54, 56))
        byte = start + rng.randrange(8)
        body.extend(
            [store(start, get(16)), store(byte, get(24, 8)), put(16, op("8Sto64", load(byte)))]
        )
    elif family in ("loop", "exhaustion"):
        g["r9"] = rng.randint(2, 4)
        body.extend(
            [put(88, op("Sub64", get(88), const(1))), branch(op("CmpNE64", get(88), const(0)), 0)]
        )
        q["fuel"] = g["r9"] + 1
        if family == "exhaustion":
            q["fuel"] -= 1
            fault = "exhausted"
    elif family == "first-fault":
        data[addr - 16] = None
        bad = [load(addr), load(25)]
        rng.shuffle(bad)
        body.append(put(16, op("8Uto64", op("Add8", *bad))))
        fault = "mem"
    elif family != "scalar":
        del q["pc"], q["mode"]
        resume = rng.randrange(100, 200)
        q["expected"] = [resume]
        ret.update(types=[], statements=[], next=const(resume))
        q["blocks"] = [dict(raw=b, continuation=None) for b in (head, ret)]
        if family in ("skip-store", "do-store", "skip-load", "do-load"):
            taken = family.startswith("skip")
            g["r9"] = int(taken)
            body.append(branch(op("CmpEQ64", get(88), const(1)), 1))
            if family.endswith("store"):
                body.append(store(addr, const(data[addr - 16] ^ 255, 8)))
            else:
                body.append(put(24, op("8Uto64", load(25 if taken else addr))))
            ret["statements"].append(put(16, op("8Uto64", load(addr))))
        elif family == "word-load":
            head["types"] = [64]
            body.extend(
                [
                    store(54, get(16)),
                    dict(wrTmp=dict(id=0, value=load(54, 64))),
                    put(24, dict(tmp=dict(id=0))),
                ]
            )
        else:
            # Call block 2, return to block 1, then return to the outer caller.
            g["r9"] = 2
            head.update(
                jumpKind="Ijk_Call", next=get(88) if family == "indirect-call" else const(2)
            )
            q["blocks"][0]["continuation"] = 1
            callee = dict(ret, address=2, statements=[scalar(rng)], next=const(1))
            q["blocks"].append(dict(raw=callee, continuation=None))
            q["fuel"] = 3
            if family == "return-mismatch":
                callee["next"] = const(resume)
                fault = "mismatch"
    return family, q, fault
