"""Produce trusted regression artifacts in the separate AutoVP environment."""

import json
from pathlib import Path
import sys

VP = Path(__file__).resolve().parents[1] / "auto-vp"
sys.path.insert(0, str(VP))
from lift import lift, base_request, inferred_calls_request
from run import translate
from test import example, put, op, Q, C, flag


def fixtures():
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
