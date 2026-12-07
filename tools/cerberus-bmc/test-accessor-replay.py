#!/usr/bin/env python3
"""Check the pinned live accessor cut and reject single-wire mutations."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def change(wire, old, new):
    if wire.count(old) != 1:
        raise ValueError(f"expected one {old!r}")
    return wire.replace(old, new)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path, help="directory with split dag/asserted/table")
    args = parser.parse_args()
    dag, asserted, table = (args.packet / n for n in ("dag", "asserted", "table"))
    wire = table.read_text(encoding="ascii")
    for line in ("(get-int 7581 619 534)", "(eq 7582 197 7581)", "(eq 7583 619 7581)",
                 "(node 687 7582 (get-int-reduce))", "(node 689 7583 (get-int-congr 690))"):
        if wire.count(line) != 1:
            raise ValueError(f"expected one {line!r}")

    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run",
           "tools/cerberus-bmc/CheckReflectedReplay.lean", str(dag), str(asserted)]
    subprocess.run([*cmd, str(table), "689", "169"], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        test = Path(tmp) / "table"
        test.write_text(change(wire, "(goal 689)", "(goal 687)"), encoding="ascii")
        subprocess.run([*cmd, str(test), "687"], check=True)
        for label, old, new in (
            ("wrong head/role", "(get-int 7581 619 534)", "(get-int 7581 603 534)"),
            ("wrong same-sort constructor argument", "(get-int 7581 619 534)", "(get-int 7581 619 351)"),
            ("missing asserted parent", "(node 690 623 (asserted))\n", ""),
            ("mismatched accepted parent", "(get-int-congr 690)", "(get-int-congr 696)"),
        ):
            test.write_text(change(wire, old, new), encoding="ascii")
            result = subprocess.run([*cmd, str(test), "689", "169"], capture_output=True, text=True)
            if result.returncode != 1 or "rejected" not in result.stderr:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
