#!/usr/bin/env python3
"""Check the exact installed accessor slice and mutations of the live packet."""

from pathlib import Path
import re
import subprocess
import sys
import tempfile


def replace(data, before, after):
    if data.count(before) != 1:
        raise ValueError(f"expected exactly one occurrence of {before!r}")
    return data.replace(before, after)


def main(dag, asserted):
    dag, asserted = Path(dag).resolve(), Path(asserted).resolve()
    root = Path(__file__).resolve().parents[2]
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run",
           "tools/cerberus-bmc/CheckInstalledAccessor.lean"]
    base = subprocess.run(cmd + [str(dag), str(asserted)], cwd=root, text=True, capture_output=True)
    if base.returncode or "accepted installed slots 167/622 and 169/623; loaded binding 17" not in base.stdout:
        raise SystemExit(base.stdout + base.stderr)
    d, a = dag.read_text(), asserted.read_text()
    roots = re.search(r"^\(assertions ([\d ]+)\)$", d, re.MULTILINE)
    if roots is None:
        raise SystemExit("missing ordered slots")
    ids = roots[1].split()
    if (ids[167], ids[169]) != ("622", "623"):
        raise SystemExit("unexpected live slot references")
    ids[167], ids[169] = ids[169], ids[167]
    swapped = replace(a, "(conclusion 622) (slot 167)", "(conclusion 623) (slot 167)")
    swapped = replace(swapped, "(conclusion 623) (slot 169)", "(conclusion 622) (slot 169)")
    cases = [
        ("other same-sort accessor operand", replace(d, "(619 int (app (access x4c6f616465645f496e74 0 0) (602)))",
                                                       "(619 int (app (access x4c6f616465645f496e74 0 0) (492)))"), a),
        ("same accessor spelling, wrong role", replace(d, "(619 int (app (access x4c6f616465645f496e74 0 0) (602)))",
                                                          "(619 int (app (access x4c6f616465645f496e74 1 0) (602)))"), a),
        ("different shared binding operand", replace(d, "bool) (602 534)))", "bool) (492 534)))"), a),
        ("reordered inner Boolean children", replace(d, "(622 bool (app (op or (bool bool) bool) (604 621)))",
                                                         "(622 bool (app (op or (bool bool) bool) (621 604)))"), a),
        ("swapped installed slots", replace(d, roots[0], "(assertions " + " ".join(ids) + ")"), swapped),
    ]
    with tempfile.TemporaryDirectory() as directory:
        dp, ap = Path(directory) / "dag", Path(directory) / "asserted"
        for name, dc, ac in cases:
            dp.write_text(dc)
            ap.write_text(ac)
            got = subprocess.run(cmd + [str(dp), str(ap)], cwd=root, text=True, capture_output=True)
            if got.returncode != 1 or got.stderr.strip() != "rejected installed accessor slice":
                raise SystemExit(f"{name}: expected checker rejection: {got.stdout}{got.stderr}")
            print(f"rejected {name}")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: test-installed-accessor.py DAG ASSERTED")
    main(*sys.argv[1:])
