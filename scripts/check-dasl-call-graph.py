"""Exercise the Lean bridge against an independently encoded DASL fixture."""

from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


CALLER = "va:0000000000001000"
CALLEE = "import:lib::callee"
GRAPH = ["silmaril/call-graph/v1", [
    ["a" * 64, "machine", "entry"],
    [[CALLEE, "café"], [CALLER, "entry"]],
    [[CALLER, "0000000000001008", "tail", "finite", [CALLEE]],
     [CALLER, "0000000000001010", "import", "open", []]],
]]
WIRE = bytes.fromhex("""
827673696c6d6172696c2f63616c6c2d67726170682f7631838378406161616161616161616161
616161616161616161616161616161616161616161616161616161616161616161616161616161
6161616161616161616161616161676d616368696e6565656e747279828272696d706f72743a6c
69623a3a63616c6c656565636166c3a9827376613a303030303030303030303030313030306565
6e74727982857376613a3030303030303030303030303130303070303030303030303030303030
31303038647461696c6666696e6974658172696d706f72743a6c69623a3a63616c6c6565857376
613a30303030303030303030303031303030703030303030303030303030303130313066696d70
6f7274646f70656e80
""")


def run(*args, valid=True):
    result = subprocess.run([sys.argv[1], *args], capture_output=True, text=True)
    assert (result.returncode == 0) == valid, (args, result.returncode, result.stderr)


def modified(path, value):
    graph = deepcopy(GRAPH)
    parent = graph
    for index in path[:-1]:
        parent = parent[index]
    parent[path[-1]] = value
    return graph


with TemporaryDirectory() as directory:
    root = Path(directory)
    expected = root / "expected.json"
    incoming = root / "incoming.dasl"
    emitted = root / "emitted.dasl"
    exported = root / "exported.json"
    expected.write_text(json.dumps(GRAPH), encoding="utf-8")
    incoming.write_bytes(WIRE)
    run("verify", expected, incoming)
    run("decode", incoming, exported)
    assert json.loads(exported.read_text(encoding="utf-8")) == GRAPH
    run("encode", exported, emitted)
    assert emitted.read_bytes() == WIRE

    invalid_json = root / "invalid.json"
    for path, value in [
        ((0,), "silmaril/call-graph/v2"),
        ((1, 0, 0), "A" * 64),
        ((1, 1), list(reversed(GRAPH[1][1]))),
        ((1, 1, 0, 0), CALLER),
        ((1, 2, 1, 0), "missing-caller"),
        ((1, 2, 1, 1), "0000000000001008"),
        ((1, 2, 1, 2), "indirect"),
        ((1, 2, 1, 3), "closed"),
        ((1, 2, 1, 4), ["missing-target"]),
        ((1, 2, 1, 4), [CALLEE, CALLEE]),
        ((1, 2, 1, 4), [CALLER, CALLEE]),
        ((1, 2, 1, 4), [0]),
    ]:
        invalid_json.write_text(json.dumps(modified(path, value)), encoding="utf-8")
        run("encode", invalid_json, emitted, valid=False)

    expected.write_text(json.dumps(modified((1, 0, 2), "other")), encoding="utf-8")
    run("verify", expected, incoming, valid=False)

    for invalid in [b"\x98\x02" + WIRE[1:], WIRE + b"\x00",
                    WIRE.replace(b"0000000000001010", b"0000000000001008")]:
        incoming.write_bytes(invalid)
        run("decode", incoming, exported, valid=False)
