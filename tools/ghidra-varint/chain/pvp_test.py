"""Trusted fixture tests. Run from the repository root with AutoPV built."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile

import pvp
from irsb import lower, E, S

PV = pvp.ROOT / "auto-pv"
sys.path.insert(0, str(PV))
from test import CMD, case, cases, unary, k
from run import compare


def stripped(x):
    return {k: x[k] for k in ("entry", "labels", "irsbs")}


def context(q):
    return {k: q[k] for k in pvp.CONTEXT}


def generated():
    requests = list(cases())
    # PF and immutable RSP must remain independent despite host slot reuse.
    q = case(unary("COPY", "PF", k(1, 255)), unary("COPY", "R9", "RSP"))
    q["regs"]["rsp"] = 1234
    requests.append(q)
    lines = subprocess.check_output(
        CMD, input="\n".join(map(json.dumps, requests)), text=True
    )
    faults = 0
    for q, line in zip(requests, lines.splitlines(), strict=True):
        emitted = compare(q, json.loads(line))
        wire = json.loads(json.dumps(stripped(emitted)))
        actual = pvp.saved(wire, context(q))["result"]
        assert actual == emitted["result"], (actual, emitted["result"])
        faults += int("error" in actual)
    print(
        f"{len(requests)-faults} successful cases and {faults} modeled faults matched"
    )


def live(folder):
    def emit(image, *opts):
        return json.loads(
            subprocess.check_output(
                [
                    sys.executable,
                    PV / "run.py",
                    image,
                    "--sleigh",
                    "hex",
                    "--require-success",
                    *opts,
                ],
                text=True,
            )
        )

    image = folder / "branch.hex"
    image.write_text("0fb607 4883f800 7404 4883c009 8806 c3")
    for byte, want in [(0, 0), (254, 263)]:
        x = emit(image, "--reg", "rsi=32", "--buffer", f"{byte:02x}")
        q = context(x["request"])
        actual = pvp.saved(stripped(x), q)["result"]
        assert actual == x["result"] and actual["regs"]["rax"] == want
        assert [
            (e["kind"], e["addr"], e["value"]) for e in actual["memory"]["events"]
        ] == [("load", 16, byte), ("store", 32, want % 256)]
    # Unknown operations must never fall back to the stored rows or result.
    invalid = x | dict(
        irsbs={a: s.replace("Add64(", "Unknown64(") for a, s in x["irsbs"].items()}
    )
    try:
        pvp.saved(invalid, q)
    except ValueError as exc:
        assert "unsupported expression" in str(exc)
    else:
        raise AssertionError("unknown IRSB operation accepted")
    # Change the physical listing while leaving upstream rows/results untouched.
    changed = stripped(x) | dict(
        irsbs={a: s.replace("Add64(", "Sub64(") for a, s in x["irsbs"].items()}
    )
    src, dst, ctx = [
        folder / f for f in ("emitted.json", "chained.json", "context.json")
    ]
    src.write_text(json.dumps(changed))
    ctx.write_text(json.dumps(q))
    cli = [
        sys.executable,
        Path(pvp.__file__),
        src,
        dst,
        "--require-success",
        "--context",
        ctx,
    ]
    subprocess.run(cli, check=True)
    actual = json.loads(dst.read_text())["result"]
    assert (
        actual["regs"]["rax"] == 245 and actual["memory"]["events"][-1]["value"] == 245
    )
    ctx.write_text(json.dumps(q | dict(fuel=0)))
    failed = subprocess.run(cli, capture_output=True, text=True)
    assert failed.returncode == 1 and "exhausted" in failed.stderr
    # Also consume the original materialized objects directly, then mutate.
    code, labels, entry = lower(x["blocks"], q["pc"])
    assert pvp.chain(code, labels, entry, q)["result"] == x["result"]
    for block in code.values():
        for stmt in block.statements:
            if (
                isinstance(stmt, S.WrTmp)
                and getattr(stmt.data, "op", None) == "Iop_Add64"
            ):
                stmt.data = E.Unop("Iop_Not64", [stmt.data.args[0]])
    altered = pvp.chain(code, labels, entry, q)
    assert altered["result"]["regs"]["rax"] == pvp.MASK - 254
    assert any(row[0] == "INT_NEGATE" for b in altered["program"] for row in b["ops"])
    assert (
        pvp.saved(
            stripped(x) | dict(irsbs={str(a): str(b) for a, b in code.items()}), q
        )["result"]
        == altered["result"]
    )
    print("branch paths, changed listings, complement and strict CLI passed")
    for opts in [
        ("--pc", "192", "--reg", "rsi=300"),
        ("--pc", "272", "--reg", "rsi=32", "--buffer", "822c"),
    ]:
        x = emit(pvp.ROOT / "codec" / "codec.hex", *opts)
        actual = pvp.saved(stripped(x), context(x["request"]))["result"]
        assert actual == x["result"] and actual["regs"]["rax"] == 2
        mem = actual["memory"]["bytes"]
        if opts[1] == "192":
            assert mem[16:18] == [130, 44]
        else:
            assert int.from_bytes(bytes(mem[32:40]), "little") == 300
    print("SQLite put/get 300 passed")


if __name__ == "__main__":
    generated()
    with tempfile.TemporaryDirectory() as folder:
        live(Path(folder))
