#!/usr/bin/env python3
"""Check the SQLite length fixture and compare every completed IMARK."""

import argparse
import json
import subprocess
import tempfile
from contextlib import nullcontext
from pathlib import Path

from program import REGS, load, require

HERE = Path(__file__).resolve().parent
SUITES = ("length", "shift", "branch", "alias")


def run(*args, cwd=HERE):
    subprocess.run(args, cwd=cwd, check=True)


def rows(path):
    with path.open(encoding="utf-8") as stream:
        return [json.loads(line) for line in stream]


def compare(label, cases, expected, actual):
    require(len(cases) == len(expected) == len(actual), f"{label}: case count mismatch")
    for i, (case, want, got) in enumerate(zip(cases, expected, actual, strict=True)):
        loc = f"{label} case {i} {case}"
        require(got.keys() == want.keys(), f"{loc}: unexpected response fields")
        require(got["status"] == want["status"], f"{loc}: wrong status {got['status']}")
        trace = got["trace"]
        require(isinstance(trace, list) and len(trace) == len(want["trace"]),
                f"{loc}: wrong trace length")
        for j, (ref, row) in enumerate(zip(want["trace"], trace, strict=True)):
            require(isinstance(row, list) and len(ref) == len(row), f"{loc} step {j}: bad row")
            for field, v, x in zip(("pc", *REGS), ref, row, strict=True):
                if type(x) is not int or x != v:
                    raise ValueError(f"{loc} step {j} PC {ref[0]} {field}: got {x}, expected {v}")


def check(out, lean_only):
    run("sha256sum", "-c", "SHA256SUMS", cwd=HERE.parent)
    run("lake", "build", "--wfail", "+Silmaril.Machine.Ghidra.Backends.Checks")
    run("lake", "env", "lean", "-DwarningAsError=true", "--run", "Cases.lean", out)
    for suite in SUITES:
        src = out / f"{suite}.json"
        cases = load(src)["cases"]
        expected = rows(out / f"{suite}.expected.jsonl")
        steps = sum(len(q["trace"]) for q in expected)
        print(f"{suite}: {len(cases)} cases, {steps} completed IMARKs", flush=True)
        if lean_only:
            continue
        dest = out / suite
        dest.mkdir()
        for backend in ("sail", "veir"):
            dst = out / f"{suite}.{backend}.jsonl"
            run(f"{backend}/run.sh", src, dst, dest)
            compare(f"{suite}/{backend}", cases, expected, rows(dst))
            print(f"{backend} matches the raw trace and status", flush=True)
    if not lean_only:
        run("sail/prove.sh", out / "length/model.sail", out / "shift/model.sail")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-only", action="store_true", help="skip both external toolchains")
    parser.add_argument("--out", type=Path, help="retain inputs, traces and generated IR in a new directory")
    args = parser.parse_args()
    if args.out:
        args.out.mkdir(parents=True)
    with (nullcontext(args.out) if args.out else tempfile.TemporaryDirectory()) as directory:
        check(Path(directory).resolve(), args.lean_only)


if __name__ == "__main__":
    main()
