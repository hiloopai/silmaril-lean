"""Differential checks on actual Lean-generated AutoPV output."""
import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from run import compare

HERE = Path(__file__).resolve().parent
BASE = json.loads((HERE / "example.json").read_text())
CMD = ["lean", "-DwarningAsError=true", "--run", HERE / "Export.lean"]


def k(n, x):
    return dict(k=dict(bytes=n, value=x))


def u(n, offset=8):
    return dict(u=dict(bytes=n, offset=offset))


def unary(op, dst, a):
    return dict(unary=dict(op=op, dst=dst, a=a))


def case(*ops):
    q = copy.deepcopy(BASE)
    q["program"][0]["ops"] = ops
    return q


def cases():
    yield BASE
    yield case(*[unary("COPY", "R9", "RDI") for _ in range(400)])
    yield BASE | dict(fuel=3)
    yield BASE | dict(pc=88, fuel=0)
    yield BASE | dict(program=[])
    yield BASE | dict(program=BASE["program"] + [dict(pc=0, size=0, ops=[])])
    jump = dict(BRANCH=dict(target=1 << 90))
    yield case(jump)
    q = case(jump)
    q["program"][1]["pc"] = 1 << 90
    yield q
    yield case(jump, jump)
    load = dict(LOAD_RAM=dict(dst="AL", addr="RDI"))
    store = dict(STORE_RAM=dict(addr="RDI", value="RAX"))
    yield case(load)
    yield case(store, load)
    yield case(store)
    yield case(dict(STORE_RAM=dict(addr=k(8, 18), value="RAX")))
    yield case(dict(STORE_RAM=dict(addr="RDI", value="EAX")))
    yield case(unary("COPY", "EAX", "RAX"))
    yield case(unary("COPY", "RAX", u(8)))
    yield case(unary("COPY", u(1, 7), "AL"))
    yield case(unary("COPY", k(1, 0), "AL"))
    yield case(unary("COPY", "CF", k(1, 256)))
    yield case(unary("COPY", u(1), "AL"), unary("COPY", u(4), "EAX"),
               unary("COPY", "CF", u(1)))
    yield case(unary("COPY", u(8), "RAX"), unary("COPY", "RAX", "RDI"),
               unary("COPY", "R9", u(8)))
    yield case(unary("BOOL_NEGATE", "CF", "ZF"), unary("INT_SEXT", "R8D", k(1, 128)),
               unary("INT_ZEXT", "R9", "R8D"), unary("POPCOUNT", "OF", "R9"))
    for n, reg in [(1, "CF"), (4, "ECX"), (8, "RDX")]:
        top = 1 << (8*n - 1)
        for x, y in [(top-1, 1), (top, 1), (2*top-1, top), (0, 0), (1, 8*n)]:
            for name in ("ADD SUB MULT AND OR XOR LEFT RIGHT EQUAL NOTEQUAL LESS SLESS "
                         "CARRY SCARRY SBORROW").split():
                dst = reg if name in "ADD SUB MULT AND OR XOR LEFT RIGHT".split() else "PF"
                yield case(dict(binary=dict(op="INT_"+name, dst=dst, a=k(n,x), b=k(n,y))))
    yield case(dict(binary=dict(op="BOOL_OR", dst="SF", a="AL", b="CF")))


def check_cli():
    cmd = [sys.executable, HERE / "run.py"]
    if os.getenv("AUTOPV_ANGR") == "1":
        cmd.append("--angr")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "fault.json"
        path.write_text(json.dumps(BASE | dict(fuel=0)))
        normal = subprocess.run([*cmd, path], capture_output=True, text=True, check=True)
        strict = subprocess.run([*cmd, "--require-success", path], capture_output=True, text=True)
        if (json.loads(normal.stdout)["result"] != {"error": "exhausted"} or
                strict.stdout != normal.stdout or strict.returncode != 1 or
                'engines agree on a modeled fault: "exhausted"' not in strict.stderr):
            raise RuntimeError("unexpected modeled-fault CLI behavior")
    ok = subprocess.check_output([*cmd, "--require-success", HERE / "example.json"], text=True)
    if "error" in json.loads(ok)["result"]:
        raise RuntimeError("expected successful execution")


def main():
    check_cli()
    requests = list(cases())
    # Last line must be rejected, even though the derived decoder ignores extra fields.
    data = "\n".join(map(json.dumps, [*requests, BASE | dict(extra=1)]))
    p = subprocess.run(CMD, input=data, capture_output=True, text=True)
    if p.returncode == 0 or "noncanonical or extra fields" not in p.stderr:
        raise RuntimeError(p.stderr)
    for q, line in zip(requests, p.stdout.splitlines(), strict=True):
        compare(q, json.loads(line), angr_check=os.getenv("AUTOPV_ANGR") == "1")
    print(f"{len(requests)} Lean / flat VEX comparisons and extra-field rejection passed")


if __name__ == "__main__":
    main()
