"""Check the serialized codec profile before either external emitter consumes it."""

import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from program import require, uint

# Bind the byte widths, local operands, accesses and edges to the two graphs
# admitted by Cases.lean. Inputs are independent of these hashes.
PROFILES = {
    "codec": "aa33c351c403bf2425f4c492889ab3ac5865fef878f33838bd4e51aac55e4895",
    "mutations": "f040d8a54f18c3a8b4ac6843bd667684aadb90ec8cffad0c6aa3f9b4ad3d29ff",
}


def digest(data):
    graph = [data["regs"], data["blocks"]]
    encoded = json.dumps(graph, sort_keys=True, separators=(",", ":")).encode("ascii")
    return hashlib.sha256(encoded).hexdigest()


def check_case(q):
    require(set(q) == {"pc", "fuel", "x", "layout", "base", "bytes", "events"},
            "unexpected codec input fields")
    require(uint(q["pc"], 8) and q["pc"] in (192, 0, 272), "unknown codec entry")
    require(uint(q["fuel"], 8) and uint(q["x"], 8) and uint(q["base"], 8),
            "expected unsigned fuel, input and base")
    require(len(q["layout"]) == 3 and all(uint(x, 8) for x in q["layout"]),
            "expected unsigned buffer, result and stack addresses")
    require(isinstance(q["bytes"], list) and len(q["bytes"]) <= 80
            and all(type(x) is int and 0 <= x <= 256 for x in q["bytes"]),
            "expected up to 80 bytes or uninitialized cells (256)")
    require(isinstance(q["events"], list), "expected an event prefix")
    for kind, tag, addr, size, value in q["events"]:
        require(kind in ("load", "store") and tag in ("buffer", "result", "scratch")
                and uint(addr, 8) and type(size) is int and size in (1, 8)
                and uint(value, size), "invalid event")


def load(path):
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    require(set(data) == {"profile", "regs", "blocks", "cases"}, "unexpected codec graph fields")
    require(PROFILES.get(data["profile"]) == digest(data), "codec graph profile mismatch")
    require(data["cases"], "no codec inputs")
    for q in data["cases"]:
        check_case(q)
    return data
