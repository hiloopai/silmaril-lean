"""Produce trusted regression artifacts in the separate AutoVP environment."""

import json
from pathlib import Path
import sys

VP = Path(__file__).resolve().parents[1] / "auto-vp"
sys.path.insert(0, str(VP))
from lift import lift, base_request, inferred_calls_request
from run import translate
from test import example, put, op, Q, C, flag, get, store, load, W


def side_exits():
    q = json.loads((VP / "calls-context.json").read_text())
    q["state"]["bytes"][0] = 7
    q["fuel"] = 2
    branch = dict(
        exit=dict(guard=op("CmpEQ64", get(16), Q(1)), target=1, jumpKind="Ijk_Boring", ipOffset=184)
    )
    head = dict(address=0, types=[8], next=Q(1), jumpKind="Ijk_Boring", ipOffset=184)
    end = dict(
        address=1,
        types=[],
        next=Q(1024),
        jumpKind="Ijk_Ret",
        ipOffset=184,
        statements=[put(16, op("8Uto64", load(Q(40))))],
    )
    q["blocks"] = [dict(raw=b, continuation=None) for b in (head, end)]
    for name, effect in [("store", store(Q(40), C(8, 91))), ("load", W(0, load(Q(80))))]:
        head["statements"] = [branch, effect]
        for taken in (0, 1):
            q["guest"]["rax"] = taken
            yield f"side-{name}-{taken}", q


def fixtures():
    yield from side_exits()
    q = json.loads((VP / "context.json").read_text())
    image = bytes.fromhex("0fb607 4883f800 7404 4883c009 8806 c3")
    blocks = list(lift(image, 0, [0, 9, 13]))
    for value in (254, 0, None):
        q["state"]["bytes"][0] = value
        yield str(value), base_request(blocks, q)
    yield "not64", base_request(list(lift(bytes.fromhex("48f7d0c3"), 0, [0])), q)
    calls = json.loads((VP / "calls-context.json").read_text())
    nested = bytes.fromhex("e801000000 c3 e801000000 c3 4883f800 7404 4883c009 c3")
    yield "calls", inferred_calls_request(nested, 0, [0, 5, 6, 11, 12, 18, 22], calls)
    calls["guest"]["rax"] = 3
    yield "indirect", inferred_calls_request(bytes.fromhex("ffd0 c3 c3"), 0, [0, 2, 3], calls)
    for name, expr in [
        ("shift", op("Shl64", Q(3), C(8, 64))),
        ("flags", flag(4, 8)),
        ("badflags", flag(4, 99)),
    ]:
        req = example()
        req["blocks"][0]["statements"].insert(0, put(24, expr))
        yield name, req
    # All direct successors of PUT and GET, including the long-value helper.
    data = bytes.fromhex((VP.parent / "codec" / "codec.hex").read_text())
    starts = [
        0,
        12,
        32,
        59,
        96,
        116,
        128,
        160,
        183,
        192,
        198,
        207,
        216,
        248,
        272,
        292,
        307,
        334,
        365,
        400,
        436,
        460,
        491,
        543,
        552,
        576,
        608,
        640,
        664,
        704,
        744,
    ]
    q.update(pc=192, fuel=1000)
    q["guest"].update(rsi=300, rip=192)
    q["state"] = dict(base=0, bytes=[None] * 80, events=[])
    yield "sqlite", base_request(list(lift(data, 0, starts)), q)


if __name__ == "__main__":
    for name, request in fixtures():
        Path(sys.argv[1], name + ".json").write_text(json.dumps(translate(request)))
