#!/usr/bin/env python3
"""Check the pinned grouped Boolean replay and typed/context mutations."""

from pathlib import Path
import subprocess
import sys
import tempfile


def replace(data, before, after):
    if data.count(before) != 1:
        raise ValueError(f"expected exactly one occurrence of {before!r}")
    return data.replace(before, after)


def main(dag, asserted, table):
    dag, asserted, table = (Path(p).resolve() for p in (dag, asserted, table))
    root = Path(__file__).resolve().parents[2]
    checker = ["lake", "env", "lean", "-DwarningAsError=true", "--run",
               "tools/cerberus-bmc/CheckScopedReplay.lean", str(dag), str(asserted)]
    base = subprocess.run(checker + [str(table), "691"], cwd=root, text=True, capture_output=True)
    if base.returncode or "accepted 319 rows; closed goal 691, ref 8108" not in base.stdout:
        raise SystemExit(base.stdout + base.stderr)
    t = table.read_text()
    propagating = replace(t, "(node 691 8108 (symm 692))))", "(node 691 8108 (symm 692))\n"
                          "(node 1 7582 (propositional 708))))")
    cases = [
        ("wrong unit premise", replace(t, "(propositional 695 698)", "(propositional 695 690)"), 691),
        ("missing unit premise", replace(t, "(propositional 695 698)", "(propositional 695)"), 691),
        ("different shared atom", replace(t, "(not 7916 620)", "(not 7916 603)"), 691),
        ("non-Boolean child", replace(t, "(or 7918 7917 620)", "(or 7918 7917 534)"), 691),
        ("wrong sorted symmetry", replace(t, "(node 691 8108 (symm 692))", "(node 691 620 (symm 692))"), 691),
        ("propagated local selected as closed", replace(propagating, "(goal 691)", "(goal 1)"), 1),
    ]
    with tempfile.TemporaryDirectory() as d:
        dest = Path(d) / "mutant.sexp"
        dest.write_text(propagating)
        inherited = subprocess.run(checker + [str(dest), "691"], cwd=root, text=True, capture_output=True)
        if inherited.returncode or "accepted 320 rows; closed goal 691" not in inherited.stdout:
            raise SystemExit(inherited.stdout + inherited.stderr)
        for name, data, goal in cases:
            dest.write_text(data)
            got = subprocess.run(checker + [str(dest), str(goal)], cwd=root, text=True, capture_output=True)
            if got.returncode != 1 or got.stderr.strip() != "rejected scoped replay":
                raise SystemExit(f"{name}: expected checker rejection: {got.stdout}{got.stderr}")
            print(f"rejected {name}")


if __name__ == "__main__":
    if len(sys.argv) != 4:
        raise SystemExit("usage: test-boolean-replay.py DAG ASSERTED TABLE")
    main(*sys.argv[1:])
