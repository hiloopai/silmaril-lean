"""Calls monitor, live lift and differential replay tests."""

from copy import deepcopy
from tempfile import TemporaryDirectory
from contextlib import redirect_stderr
from io import StringIO
from run import main
import json
from pathlib import Path

from lift import lift, calls_request, inferred_calls_request, _validate_fallthrough
from run import translate, engine
from test import C, Q, get, put, flag, op

IMAGE = bytes.fromhex("e801000000 c3 e801000000 c3 4883f800 7404 4883c005 c3")


def test():
    context = json.loads(Path(__file__).with_name("calls-context.json").read_text())
    # A real callee complements RAX and returns through the monitored stack.
    neg = inferred_calls_request(bytes.fromhex("e801000000 c3 48f7d0c3"), 0, [0, 5, 6], context)
    out = json.loads(json.dumps(translate(neg)))
    assert engine.execute(out["program"], out["context"]) == out["result"]
    assert out["result"]["ok"]["guest"]["rax"] == ((1 << 64) - 1) ^ context["guest"]["rax"]
    blocks = list(lift(IMAGE, 0, [0, 5, 6, 11, 12, 18, 22]))
    for bad in [{}, {0: 5, 6: 12}, {0: 5, 6: 11, 5: 6}]:
        try:
            calls_request(blocks, context, bad)
        except ValueError:
            pass
        else:
            raise AssertionError(bad)
    x = inferred_calls_request(IMAGE, 0, [b.addr for b in blocks], context)
    assert x == calls_request(blocks, context, {0: 5, 6: 11})
    indirect = inferred_calls_request(
        bytes.fromhex("4883c005 ffd0"), 100, [100], context
    )
    assert indirect["blocks"][0]["continuation"] == 106
    for field in ("mark", "store"):
        raw = deepcopy(x["blocks"][0]["raw"])
        stmt = next(s[field] for s in raw["statements"] if field in s)
        if field == "mark":
            stmt["address"] += 1
        else:
            stmt["value"] = Q(4)
        try:
            _validate_fallthrough(raw, 5)
        except ValueError as exc:
            assert "cannot infer" in str(exc)
        else:
            raise AssertionError(field)
    try:
        inferred_calls_request(IMAGE, 0, [0, 0], context)
    except ValueError as exc:
        assert "duplicate" in str(exc)
    else:
        raise AssertionError("duplicate call site")
    for a in [0, 2]:
        x["guest"]["rax"] = a
        out = json.loads(json.dumps(translate(x)))
        assert engine.execute(out["program"], out["context"]) == out["result"]
        s = out["result"]["ok"]
        assert (
            not s["expected"] and s["guest"]["rip"] == 1024 and s["guest"]["rsp"] == 64
        )
        assert s["guest"]["rax"] == (7 if a else 0)
        assert [
            (e["kind"], e["addr"], e["size"], e["value"]) for e in s["memory"]["events"]
        ] == [
            ("store", 48, 8, 5),
            ("store", 40, 8, 11),
            ("load", 40, 8, 11),
            ("load", 48, 8, 5),
            ("load", 56, 8, 1024),
        ]

    def error(y, f):
        assert translate(y)["result"] == {"error": f}

    def vex(f):
        return {"vex": {"fault": f}}

    error(x | dict(fuel=5), vex("exhausted"))
    error(x | dict(blocks=[]), dict(missingPC=dict(pc=0)))
    error(x | dict(blocks=x["blocks"] * 2), dict(duplicatePC=dict(pc=0)))
    error(x | dict(expected=[99]), dict(mismatch=dict(expected=99, actual=1024)))
    error(x | dict(layout=x["layout"] | dict(buffer=48)), "metadata")
    with TemporaryDirectory() as tmp:
        src, dest = Path(tmp) / "input.json", Path(tmp) / "output.json"
        src.write_text(json.dumps(x | dict(expected=[], fuel=0, blocks=[])))
        for flags, status in [([], 0), (["--require-success"], 1)]:
            with redirect_stderr(StringIO()) as diagnostic:
                assert main([str(src), str(dest), *flags]) == status
            assert "no work performed" in diagnostic.getvalue()
            assert "ok" in json.loads(dest.read_text())["result"]
    y = deepcopy(x)
    y["state"]["bytes"][19] = None
    error(y, vex(dict(mem=dict(f=dict(uninitialized=dict(addr=59))))))
    y["state"]["bytes"].pop()
    error(y, vex(dict(mem=dict(f=dict(bounds=dict(kind="load", addr=56, size=8))))))
    y = deepcopy(x)
    for resume in [None, 2**64]:
        y["blocks"][0]["continuation"] = resume
        error(y, "metadata")
    y["blocks"][0]["raw"]["next"] = C(8, 6)
    error(y, vex("badNext"))
    y = deepcopy(x)
    y["blocks"][0]["raw"]["ipOffset"] = 0
    error(y, "metadata")
    y = deepcopy(x)
    y["blocks"][0]["raw"]["next"] = op("Add64", get(16), Q(4))
    y["blocks"][4]["raw"]["next"] = op("Add64", get(16), Q(16))
    y["blocks"][0]["raw"]["statements"].insert(0, put(24, flag(4, 8)))
    out = translate(y)
    assert "ok" in out["result"]
    assert {"CALLIND", "BRANCHIND", "CALL", "RETURN"} <= {
        op[0] for b in out["program"] for op in b["ops"]
    }
    for opcode, replacement in [
        ("CALLIND", "BRANCHIND"),
        ("BRANCHIND", "CALLIND"),
        ("RETURN", "CBRANCH"),
    ]:
        altered = json.loads(json.dumps(out["program"]))
        row = next(row for b in altered for row in b["ops"] if row[0] == opcode)
        row[0] = replacement
        try:
            engine.execute(altered, out["context"])
        except ValueError as exc:
            assert "incompatible" in str(exc)
        else:
            raise AssertionError(replacement)
    # An early exit skips both an invalid statement and missing call metadata.
    y = deepcopy(x)
    b = y["blocks"][0]
    b["continuation"] = None
    b["raw"]["statements"] = [
        dict(exit=dict(guard=C(1, 1), target=5, jumpKind="Ijk_Boring", ipOffset=184)),
        put(48, C(8, 0)),
    ]
    assert "ok" in translate(y)["result"]
    b["raw"]["statements"][0]["exit"]["guard"] = C(1, 0)
    error(y, vex(dict(typeMismatch=dict(expected=64, actual=8))))
    print("Calls passed")


if __name__ == "__main__":
    test()
