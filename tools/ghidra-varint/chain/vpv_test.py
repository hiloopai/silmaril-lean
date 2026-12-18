"""Run with angr Python. Argument is the pinned AutoVP Python executable."""

from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import vpv

HERE = Path(__file__).resolve().parent


def cli(directory, artifact, status):
    src, dst = directory / "stripped.json", directory / "chained.json"
    src.write_text(json.dumps(artifact))
    proc = subprocess.run(
        [sys.executable, HERE / "vpv.py", src, dst, "--require-success"],
        capture_output=True,
        text=True,
    )
    assert proc.returncode == status, proc.stderr
    return json.loads(dst.read_text()), proc.stderr


def reference(n):
    wide = n >= 2**56
    data = [n & (255 if wide else 127)]
    n >>= 8 if wide else 7
    while n or wide and len(data) < 9:
        data.append(128 | (n & 127))
        n >>= 7
    return data[::-1]


def sqlite(artifact):
    p = vpv.Program(artifact["program"], False)
    values = [
        0,
        127,
        128,
        300,
        16384,
        2**21,
        2**32,
        2**35,
        2**42,
        2**49,
        2**56 - 1,
        2**56,
        2**64 - 1,
    ]
    for n in values:
        q = deepcopy(artifact["context"])
        q["guest"]["rsi"] = n
        g, m = vpv.execute(p, q, [])["ok"]
        size = g["rax"] & 0xFFFFFFFF
        buf = m["bytes"][16 : 16 + size]
        assert buf == reference(n)
        q["pc"] = q["guest"]["rip"] = 272
        q["guest"]["rsi"] = 32
        q["state"]["bytes"][16 : 16 + size] = buf
        g, m = vpv.execute(p, q, [])["ok"]
        assert (g["rax"] & 255) == size
        assert int.from_bytes(bytes(m["bytes"][32:40]), "little") == n
    print("SQLite: 13 PUT/GET pairs, lengths 1 through 9")


def side_exits(saved):
    bounds = {"mem": {"f": {"bounds": dict(kind="load", addr=80, size=1)}}}
    for effect in ("store", "load"):
        for taken in (0, 1):
            a = saved[f"side-{effect}-{taken}"]
            r = vpv.chain(a)["result"]
            faults = effect == "load" and not taken
            if faults:
                assert r == {"error": {"vex": {"fault": bounds}}}
            else:
                value = 7 if taken else 91
                assert r["ok"]["guest"]["rax"] == value
                events = r["ok"]["memory"]["events"]
                expected = [("load", 7)] if taken else [("store", 91), ("load", 91)]
                assert [(e["kind"], e["value"]) for e in events] == expected
            # The untaken load still faults within one source step. All
            # other paths need a second fetch to execute the return block.
            a["context"]["fuel"] = 1
            assert vpv.chain(a)["result"] == {
                "error": {"vex": {"fault": bounds if faults else "exhausted"}}
            }


def test(directory):
    saved = {}
    for path in sorted(directory.glob("*.json")):
        x = json.loads(path.read_text())
        stripped = {key: x[key] for key in ("program", "context")}
        assert "blocks" not in stripped["context"]
        out = vpv.chain(stripped)
        assert out["trace"] and out["result"] == x["result"], path.stem
        saved[path.stem] = stripped
    print(len(saved), "stripped AutoVP artifact comparisons")
    side_exits(saved)
    a = saved["254"]
    out, _ = cli(directory, a, 0)
    g, m = out["result"]["ok"]
    assert g["rax"] == 263 and [e["value"] for e in m["events"]] == [254, 7]
    (add,) = [op for op in a["program"][1]["ops"] if op[0] == "INT_ADD"]
    add[0] = "INT_SUB"
    g, m = vpv.chain(a)["result"]["ok"]
    assert g["rax"] == 245 and m["bytes"][16] == 245
    add[0] = "INT_NEGATE"
    add[2].pop()
    out = vpv.chain(a)
    assert out["result"]["ok"][0]["rax"] == vpv.MASK ^ 254
    assert any("Not64" in s for s in out["irsbs"].values())
    a = saved["None"]
    out, msg = cli(directory, a, 1)
    assert "uninitialized" in msg and "error" in out["result"]
    a["context"]["guest"]["rdi"] = 80
    assert vpv.chain(a)["result"] == {
        "error": {"mem": {"f": {"bounds": dict(kind="load", addr=80, size=1)}}}
    }
    a["context"].update(pc=999, fuel=0)
    assert vpv.chain(a)["result"] == {"error": "exhausted"}
    a["context"]["fuel"] = 1
    assert vpv.chain(a)["result"] == {"error": {"badPC": {"pc": 999}}}
    a = saved["calls"]
    a["context"]["expected"] = [12]
    assert vpv.chain(a)["result"] == {"error": {"mismatch": {"expected": 12, "actual": 1024}}}
    a["context"]["expected"] = []
    out, msg = cli(directory, a, 1)
    assert "no blocks executed" in msg and not out["trace"]
    a["context"]["expected"] = [1024]
    a["program"].append(a["program"][0])
    a["context"]["layout"]["rsp"] = 0
    assert vpv.chain(a)["result"] == {"error": {"duplicatePC": {"pc": 0}}}
    a["program"].pop()
    assert vpv.chain(a)["result"] == {"error": "metadata"}
    a["program"][0]["monitor"] = {}
    try:
        vpv.chain(a)
    except ValueError as exc:
        assert "monitor" in str(exc)
    else:
        raise AssertionError("missing monitor accepted")
    sqlite(saved["sqlite"])


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        subprocess.run([sys.argv[1], HERE / "vpv_fixtures.py", tmp], check=True)
        test(Path(tmp))
