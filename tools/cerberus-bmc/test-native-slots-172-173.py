#!/usr/bin/env python3
"""Check the exact slot elaborations on the unchanged parent-1281 packet."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path, help="directory containing split dag/asserted/table")
    args = parser.parse_args()
    dag, asserted, table = (args.packet / n for n in ("dag", "asserted", "table"))
    wire = dag.read_text(encoding="ascii")
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run",
           "tools/cerberus-bmc/CheckNativeSlots172173.lean"]
    subprocess.run([*cmd, str(dag), str(asserted), str(table)], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        test = Path(tmp) / "dag"
        for label, old, new in (
            ("renamed pointer", "x5f3530395f353131213732", "x5f3530395f353131213733"),
            ("renamed alias", "x3f5f343833213731", "x3f5f343833213733"),
            ("renamed address", "x626173655f616464725f3121313338", "x626173655f616464725f3121313339"),
            ("modified provenance literal", "(78 int (int-lit 1))", "(78 int (int-lit 2))"),
        ):
            if old not in wire or new in wire:
                raise ValueError(f"cannot construct isolated negative control {label}")
            test.write_text(wire.replace(old, new), encoding="ascii")
            result = subprocess.run([*cmd, str(test), str(asserted), str(table)], capture_output=True, text=True)
            if result.returncode != 1 or "rejected native slot elaboration" not in result.stderr:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
