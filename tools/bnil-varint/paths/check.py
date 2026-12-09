#!/usr/bin/env python3
"""Build and replay the pinned two-mode BNIL path checks in a fresh directory."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FIXTURES = HERE.parent / "fixtures"
TIERS = ("llil", "mlil_ssa", "hlil_ssa")
CUTS = [0] + [1 << k for k in range(7, 64, 7)] + [1 << 64]
CELLS = [*range(4096, 4105), *range(8192, 8200), *range(16374, 16384)]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(*cmd, timeout=60):
    proc = subprocess.run(cmd, cwd=HERE, timeout=timeout, text=True, capture_output=True)
    if proc.returncode or proc.stderr:
        raise ValueError(f"{cmd[0]} exited {proc.returncode}\n{proc.stderr}\n{proc.stdout[-1200:]}")
    return proc.stdout


def inspect_paths(root):
    records = json.loads((root / "paths.json").read_text())
    queries = (root / "paths.smt2").read_text().split("(reset)\n")
    bands = [(f"{tier}_{mode}_{i}", lo, end - 1)
             for tier in TIERS for mode in ("public", "helper")
             for i, (lo, end) in enumerate(zip(CUTS, CUTS[1:]), 1)]
    require(len(records) == len(bands) == len(queries) - 1 and queries[0] == "",
            "incomplete path matrix")
    observations = {}
    for (name, lo, hi), row, query in zip(bands, records, queries[1:]):
        require((row["name"], row["lo"], row["hi"]) == (name, str(lo), str(hi)),
                f"{name}: wrong path or band")
        points = [int(x) for x in row["witnesses"]]
        require(points[:3] == [lo, (lo + hi) // 2, hi] and len(set(points)) == len(points)
                and all(lo <= x <= hi for x in points), f"{name}: invalid witnesses")
        require(len(row["steps"]) == 3 and all(0 < n <= 141 for n in row["steps"])
                and {b[0] for b in row["blocks"]} == {0, 1, 2}, f"{name}: incomplete path")
        init, guards, events = row["initialized"], row["guards"], row["events"]
        require(len(init) == len(CELLS) and all(type(b) is bool for b in init)
                and events and guards and set(guards) <= {"0", "1"}, f"{name}: incomplete state")
        mode_band = name.rsplit("_", 2)[1:]
        shape = (init, events, points)
        require(observations.setdefault(tuple(mode_band), shape) == shape,
                f"{name}: tier disagreement on event metadata, initialization or witness inputs")
        # Audit what actually went into the solver, including the single domain assumption.
        lines = query.splitlines()
        domain = f"(assert (and (bvuge x (_ bv{lo} 64)) (bvule x (_ bv{hi} 64))))"
        assertions = [s for s in lines if s.startswith("(assert")]
        require(len(lines) > 1 and lines[1] == f'(echo "{name}")'
                and assertions == [domain, "(assert (not (and", "(assert (not (and"],
                f"{name}: unexpected assertions")
        labels = [f"{key}_{i}" for key, count in [
            ("guard", len(guards)), ("address", len(events)), ("return", 3),
            ("payload", len(events))] for i in range(count)]
        labels += [f"byte_{a}" for a, present in zip(CELLS, init) if present]
        require([s.split(" ; ")[-1] for s in lines if s.startswith("  (= ")] == labels,
                f"{name}: missing or extra obligations")
    return records


def solve(root, z3, stem, names, expected):
    output = run(z3, "-smt2", root / f"{stem}.smt2")
    lines = output.splitlines()
    stride = 1 + len(expected)
    for i, name in enumerate(names):
        got = lines[i * stride:(i + 1) * stride]
        require(got == [name, *expected], f"{name}: expected {expected}, received {got}")
    require(len(lines) == stride * len(names), f"{stem}: extra solver output")
    (root / f"{stem}.answers").write_text(output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="retain successful replay in a new directory")
    args = parser.parse_args()
    if args.out:
        require(not args.out.exists(), f"{args.out} already exists")
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"]
    z3 = shutil.which(os.environ.get("Z3_BIN", "z3"))
    require(z3, "install Z3 on PATH or set Z3_BIN")
    z3 = Path(z3).resolve()
    print(run(z3, "--version").strip())
    sums = (FIXTURES / "SHA256SUMS").read_text().splitlines()
    for filename in ("varint", "varint.json"):
        digest = hashlib.sha256((FIXTURES / filename).read_bytes()).hexdigest()
        require(f"{digest}  {filename}" in sums, f"fixture checksum mismatch: {filename}")
    run("lake", "--wfail", "build", timeout=240)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        print(run(".lake/build/bin/bnil-paths", FIXTURES / "varint.json", root).strip())
        rows = inspect_paths(root)
        solve(root, z3, "paths", [r["name"] for r in rows],
              ["sat", "unsat", "unsat"])
        solve(root, z3, "controls", ["changed_guard", "changed_store"],
              ["sat", "sat", "unsat", "unsat"])
        count = sum(len(r["witnesses"]) for r in rows)
        require(count == 198, f"unexpected witness count {count}")
        if args.out:
            shutil.copytree(root, args.out)
    steps = [max(ns) for ns in zip(*(r["steps"] for r in rows))]
    print(f"{len(rows)} nonempty paths agreed, {count} concrete runs, "
          f"max steps {steps}, max events {max(len(r['events']) for r in rows)}")
    print("Both valid mutants had exactly the expected counterexample in their tested band.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        raise SystemExit(f"path check failed: {error}") from error
