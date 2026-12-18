"""Optional integration tests using the pinned live PyVEX lifter."""

import json
import subprocess
import sys
from tempfile import TemporaryDirectory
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
    complement = base_request(single("48f7d0c3"), context)
    flags = dict(ccOp=99, ccDep1=0x1234, ccDep2=5, ccNdep=7)
    mask = (1 << 64) - 1
    for value in (0, mask, 0x8000000000000001):
        complement["guest"] = dict(context["guest"], rax=value, **flags)
        out = json.loads(json.dumps(translate(complement)))
        assert engine.execute(out["program"], out["context"]) == out["result"]
        guest, memory = out["result"]["ok"]
        assert guest["rax"] == value ^ mask
        assert all(guest[k] == v for k, v in flags.items())
        assert memory == complement["state"]
        assert {"INT_AND", "INT_XOR"} <= {op for op, _, _ in out["program"][0]["ops"]}

    out = translate(base_request(single("f7d0c3"), context))
    assert out["result"] == {
        "error": {"unsupportedOp": {"name": "Iop_Not32", "arity": 1}}
    }
    context["guest"]["rax"] = 0x1234
    al = base_request(single("0fb6c0c3"), context)
    out = translate(al)
    assert out["result"]["ok"][0]["rax"] == 0x34
    assert any(("unique", 16, 1) in inputs for _, _, inputs in out["program"][0]["ops"])
    for image, fault in [
        ("0fb6c4c3", dict(badGuestAccess=dict(offset=17, width=8))),
        ("b001c3", dict(badGuestAccess=dict(offset=16, width=8))),
        ("0fb7c0c3", dict(badWidth=dict(width=16))),
        ("488b07c3", dict(badWidth=dict(width=64))),
    ]:
        assert translate(base_request(single(image), context))["result"] == {
            "error": fault
        }
    with TemporaryDirectory() as tmp:
        src, dest = Path(tmp) / "in.json", Path(tmp) / "out.json"
        cmd = [sys.executable, Path(__file__).with_name("run.py"), src, dest]
        src.write_text(json.dumps(base_request(single("f7d0c3"), context)))
        for flags, status in [([], 0), (["--require-success"], 1)]:
            run = subprocess.run(cmd + flags, capture_output=True, text=True)
            assert (
                run.returncode == status
                and "source fault" in run.stderr
                and "Iop_Not32" in run.stderr
            )
            assert "unsupportedOp" in json.loads(dest.read_text())["result"]["error"]
            dest.unlink()
        src.write_text(json.dumps(complement))
        subprocess.run(cmd + ["--require-success"], check=True)
        assert json.loads(dest.read_text())["result"]["ok"][0]["rax"] == 0x7FFFFFFFFFFFFFFE
        dest.unlink()
        src.write_text(json.dumps(al))
        subprocess.run(cmd + ["--require-success"], check=True)
        assert "ok" in json.loads(dest.read_text())["result"]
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
