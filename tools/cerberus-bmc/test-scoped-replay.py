#!/usr/bin/env python3
"""Replay the pinned 698 packet and reject targeted mutations of that packet."""

import pathlib
import subprocess
import sys
import tempfile


def replace(data, before, after):
    if data.count(before) != 1:
        raise ValueError(f"expected exactly one occurrence of {before!r}")
    return data.replace(before, after)


def main(dag, asserted, table):
    dag, asserted, table = (pathlib.Path(p).resolve() for p in (dag, asserted, table))
    d, t = dag.read_text(), table.read_text()
    root = pathlib.Path(__file__).resolve().parents[2]
    command = ["lake", "env", "lean", "-DwarningAsError=true", "--run",
               "tools/cerberus-bmc/CheckScopedReplay.lean"]

    def check(dag, table, goal, expected):
        run = subprocess.run(command + [str(dag), str(asserted), str(table), str(goal)],
                             cwd=root, text=True, capture_output=True, check=False)
        if expected:
            if run.returncode != 0 or "accepted 72 rows; closed goal 698, ref 603" not in run.stdout:
                raise SystemExit(run.stdout + run.stderr)
        elif run.returncode != 1 or run.stderr.strip() != "rejected scoped replay":
            raise SystemExit(f"expected checker rejection, got {run.returncode}: {run.stdout}{run.stderr}")

    check(dag, table, 698, True)
    mutations = [
        ("local-hypothesis-as-goal", "(goal 698)", "(goal 708)", 708),
        ("local-conflict-as-goal", "(goal 698)", "(goal 707)", 707),
        ("local-hypothesis-as-input", "(node 708 7582 (hypothesis))", "(node 708 7582 (asserted))", 698),
        ("wrong-discharged-formula", "(node 706 493 (discharge-one 707))", "(node 706 603 (discharge-one 707))", 698),
        ("discharge-without-conflict", "(discharge-one 707)", "(discharge-one 708)", 698),
        ("wrong-constructor-parent", "(specified-conflict 708 702)", "(specified-conflict 708 701)", 698),
        ("wrong-recognizer-operand", "(not 7582 493)", "(not 7582 603)", 698),
        ("missing-checked-boolean-rewrite", "(mp 699 709)", "(mp 699 705)", 698),
    ]
    with tempfile.TemporaryDirectory() as directory:
        changed = pathlib.Path(directory) / "mutant"
        for name, before, after, goal in mutations:
            changed.write_text(replace(t, before, after))
            check(dag, changed, goal, False)
            print(f"rejected {name}")
        # All added rules type-check; the copied hypothesis still has a context.
        local = replace(t, "(eq 7585 7584 603))", "(eq 7585 7584 603)\n(eq 7586 7582 127)\n(eq 7587 7586 7582))")
        local = replace(local, "(node 698 603 (mp 699 709))", "(node 1 7586 (iff-true 708))\n"
                        "(node 2 7587 (rewrite-eq-true))\n(node 698 7582 (mp 1 2))")
        changed.write_text(local)
        check(dag, changed, 698, False)
        print("rejected propagated local assumption as closed goal")
        changed.write_text(replace(d, "(493 bool (app (is x4c6f616465645f496e74 0) (492)))",
                                       "(493 bool (app (is x4c6f616465645f496e74 1) (492)))"))
        check(changed, table, 698, False)
        print("rejected wrong recognizer declaration ordinal")


if __name__ == "__main__":
    if len(sys.argv) != 4:
        raise SystemExit("usage: test-scoped-replay.py DAG ASSERTED SCOPED-TABLE")
    main(*sys.argv[1:])
