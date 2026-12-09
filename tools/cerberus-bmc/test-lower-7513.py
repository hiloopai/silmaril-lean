#!/usr/bin/env python3
"""Exercise the bounded ref-7513 elaboration on the pinned packet."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path, help="directory with split dag/asserted")
    args = parser.parse_args()
    dag, asserted = (args.packet / n for n in ("dag", "asserted"))
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run",
           "tools/cerberus-bmc/CheckLower7513.lean"]
    subprocess.run([*cmd, str(dag), str(asserted)], check=True)
    wire = dag.read_text(encoding="ascii")
    comparator = "(7513 bool (app (op ge (int int) bool) (1356 7512)))"
    controls = (
        ("reversed comparison operands", comparator, comparator.replace("1356 7512", "7512 1356")),
        ("wrong allocation head", "(7512 int (app (uf x5f5f616c6c6f635f6d696e2131 (int) int) (7509)))",
         "(7512 int (app (uf x5f5f616c6c6f635f6d61782132 (int) int) (7509)))"),
        ("different ordered payload child", "(7508 7511 7513 7516", "(7508 7513 7511 7516"),
        ("different pointer on index path", "(1338 (dt x416464725f504e5649) (app (access x5074725f504e5649 0 1) (631)))",
         "(1338 (dt x416464725f504e5649) (app (access x5074725f504e5649 0 1) (530)))"),
    )
    with tempfile.TemporaryDirectory() as tmp:
        test = Path(tmp) / "dag"
        for label, old, new in controls:
            if wire.count(old) != 1:
                raise ValueError(f"expected one {old!r}")
            test.write_text(wire.replace(old, new), encoding="ascii")
            result = subprocess.run([*cmd, str(test), str(asserted)], capture_output=True, text=True)
            if result.returncode != 1 or "rejected exact lower elaboration" not in result.stderr:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
