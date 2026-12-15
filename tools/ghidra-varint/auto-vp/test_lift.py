"""Optional integration tests using the pinned live PyVEX lifter."""

import json
from pathlib import Path
from lift import base_request, extract_blocks, lift, literal
from run import translate, engine

IMAGE = bytes.fromhex("0fb607 4883f800 7404 4883c005 8806 c3")


def test():
    context = json.loads(Path(__file__).with_name("context.json").read_text())
    blocks = list(lift(IMAGE, 0, [0, 9, 13]))
    request = base_request(blocks, context)
    for value, expected in [(254, 259), (0, 0)]:
        request["state"]["bytes"][0] = value
        out = json.loads(json.dumps(translate(request)))
        assert engine.execute(out["program"], out["context"]) == out["result"]
        g, s = out["result"]["ok"]
        assert g["rax"] == expected and s["bytes"][16] == expected % 256
        assert [(e["kind"], e["addr"], e["value"]) for e in s["events"]] == [
            ("load", 16, value),
            ("store", 32, expected % 256),
        ]

    def single(hexcode):
        return list(lift(bytes.fromhex(hexcode), 0, [0]))

    call = single("e800010000")
    assert extract_blocks(call)[0]["jumpKind"] == "Ijk_Call"
    for bs, message in [
        (call, "Ijk_Call"),
        (single("0fa2c3"), "Ist_Dirty"),
        (single("0f58c1c3"), "non-integer"),
    ]:
        try:
            base_request(bs, context)
        except ValueError as exc:
            assert message in str(exc), str(exc)
        else:
            raise AssertionError(message)
    out = translate(base_request(single("48f7d0c3"), context))
    assert out["result"] == {
        "error": {"unsupportedOp": {"name": "Iop_Not64", "arity": 1}}
    }
    for text in [".tmp 0 #eval 1", '.opaque "x" "y"', '.op "x" [.tmp 0,]']:
        try:
            literal(text)
        except ValueError:
            pass
        else:
            raise AssertionError(text)
    print("live lift passed")


if __name__ == "__main__":
    test()
