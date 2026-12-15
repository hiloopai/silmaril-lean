import json
import subprocess
from copy import deepcopy

from run import translate, engine


def C(w, x):
    return dict(const=dict(width=w, value=x))


def Q(x):
    return C(64, x)


def T(i):
    return dict(tmp=dict(id=i))


def W(i, v):
    return dict(wrTmp=dict(id=i, value=v))


def put(o, v):
    return dict(put=dict(offset=o, value=v))


def get(o):
    return dict(get=dict(offset=o, width=64))


def op(n, *args):
    return dict(op=dict(name="Iop_" + n, args=list(args)))


def load(a, w=8):
    return dict(load=dict(endian="le", width=w, addr=a))


def store(a, v):
    return dict(store=dict(endian="le", addr=a, value=v))


def flag(c, k):
    return dict(
        ccall=dict(
            callee="amd64g_calculate_condition",
            retWidth=64,
            args=[Q(c), Q(k), get(16), Q(1), Q(0)],
        )
    )


def example():
    ret = [
        dict(mark=dict(address=1, length=1, delta=0)),
        W(0, get(48)),
        W(1, load(T(0), 64)),
        W(2, op("Add64", T(0), Q(8))),
        put(48, T(2)),
        W(3, op("Sub64", T(2), Q(128))),
        dict(abiHint=dict(base=T(3), len=128, nia=T(1))),
    ]
    body = [
        store(Q(16), Q(0x80FF)),
        W(0, dict(ite=dict(cond=C(1, 0), ifTrue=load(Q(16)), ifFalse=load(Q(17))))),
        put(16, op("8Sto64", T(0))),
        put(24, flag(8, 8)),
        dict(
            exit=dict(
                guard=op("64to1", get(24)),
                target=1,
                jumpKind="Ijk_Boring",
                ipOffset=184,
            )
        ),
    ]
    blocks = [
        dict(
            address=0,
            types=[8],
            statements=body,
            next=Q(99),
            jumpKind="Ijk_Boring",
            ipOffset=184,
        ),
        dict(
            address=1,
            types=[64] * 4,
            statements=ret,
            next=T(1),
            jumpKind="Ijk_Ret",
            ipOffset=184,
        ),
    ]
    return dict(
        blocks=blocks,
        mode="withMemory",
        layout=dict(buffer=16, result=32, rsp=64),
        guest=dict.fromkeys(engine.REG.values(), 0),
        state=dict(base=16, bytes=[None] * 24, events=[]),
        pc=0,
        fuel=3,
    )


def test():
    x = example()
    out = json.loads(json.dumps(translate(x)))
    assert engine.execute(out["program"], out["context"]) == out["result"]
    g, s = out["result"]["ok"]
    assert g["rax"] == 2**64 - 128 and [e["addr"] for e in s["events"]] == [16, 16, 17]
    for stmt in [
        W(0, load(Q(16))),
        store(Q(23), Q(0)),
        put(16, op("Shl64", Q(1), C(8, 64))),
        put(16, flag(12, 99)),
        put(16, flag(12, 0)),
        put(16, T(99)),
        put(16, op("unknown", Q(0))),
        W(0, C(3, 1)),
        put(16, C(64, 2**90)),
        W(0, Q(1)),
    ]:
        y = deepcopy(x)
        y["blocks"][0]["statements"].insert(0, stmt)
        assert "error" in translate(y)["result"]
    for changes in [dict(fuel=1), dict(pc=99), dict(mode="regOnly")]:
        assert "error" in translate(x | changes)["result"]
    for changes in [
        dict(extra=1),
        dict(mode="other"),
        dict(fuel=-1),
        dict(state=x["state"] | dict(bytes=[256])),
    ]:
        try:
            translate(x | changes)
        except subprocess.CalledProcessError:
            continue
        raise AssertionError(changes)
    y = example()
    y["blocks"][0].update(
        next=Q(1),
        statements=[
            store(Q(16), flag(c, k)) for k in [0, 8, 17, 19, 36] for c in range(12)
        ],
    )
    y["guest"]["rax"] = 2**63
    assert len(translate(y)["result"]["ok"][1]["events"]) == 60
    y["state"]["base"] = y["layout"]["buffer"] = 2**64 - 1
    y["blocks"][0]["statements"] = [store(Q(2**64 - 1), Q(123))]
    assert translate(y)["result"]["ok"][1]["bytes"][0] == 123
    y = example()
    y["blocks"][0].update(
        next=Q(0),
        statements=[
            put(16, op("Add64", get(16), Q(1))),
            dict(
                exit=dict(
                    guard=op("CmpEQ64", get(16), Q(2)),
                    target=1,
                    jumpKind="Ijk_Boring",
                    ipOffset=184,
                )
            ),
        ],
    )
    y["blocks"].append(y["blocks"][1] | dict(address=0))
    assert translate(y)["result"]["ok"][0]["rax"] == 2
    # Observe every scalar result, including one-bit and narrow results.
    values = []

    def observe(w, e):
        values.append(store(Q(16), e if w == 64 else op(f"{w}Uto64", e)))

    for w in [8, 32, 64]:
        a, b = C(w, 2**w - 2), C(w, 3)
        for k in ["Add", "Sub", "Mul", "And", "Or", "Xor"]:
            observe(w, op(f"{k}{w}", a, b))
        for k in ["Shl", "Shr"]:
            observe(w, op(f"{k}{w}", a, C(8, w - 1)))
        names = [f"CmpEQ{w}", f"CmpNE{w}"]
        if w >= 32:
            names.extend([f"CmpLT{w}S", f"CmpLT{w}U"])
        if w == 64:
            names.append("CmpLE64U")
        for name in names:
            observe(1, op(name, a, b))
        for t in [1, 8, 32, 64]:
            if t < w and w >= 32:
                observe(t, op(f"{w}to{t}", a))
            if t > w:
                for sign in "US":
                    observe(t, op(f"{w}{sign}to{t}", a))
    for t in [8, 32, 64]:
        observe(t, op(f"1Uto{t}", op("Not1", C(1, 0))))
    y = example()
    y["blocks"][0].update(statements=values, next=Q(1))
    assert len(translate(y)["result"]["ok"][1]["events"]) == len(values)
    print("passed")


if __name__ == "__main__":
    test()
