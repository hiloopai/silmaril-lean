#!/usr/bin/env python3
"""Check the pinned typed-site join and reject same-sort declaration swaps."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path, help="directory containing split dag/asserted")
    args = parser.parse_args()
    dag, asserted = (args.packet / n for n in ("dag", "asserted"))
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run",
           "tools/cerberus-bmc/CheckBoundsRealization.lean"]
    subprocess.run([*cmd, str(dag), str(asserted)], check=True)
    wire = dag.read_text(encoding="ascii")
    original = "(631 (dt x5074725f504e5649) (app (uf x5f3530395f353131213732 () (dt x5074725f504e5649)) ()))"
    if wire.count(original) != 1:
        raise ValueError("expected the exact pinned pointer declaration")
    controls = (
        ("unregistered same-sort pointer declaration", "different_ptr!72", "unknown exact pointer site for 7513"),
        ("other registered same-sort pointer declaration", "_501_518!79", "different exact pointer site for 7513/7515"),
    )
    with tempfile.TemporaryDirectory() as tmp:
        test = Path(tmp) / "dag"
        for label, name, error in controls:
            term = original.replace("5f3530395f353131213732", name.encode("ascii").hex())
            test.write_text(wire.replace(original, term), encoding="ascii")
            result = subprocess.run([*cmd, str(test), str(asserted)], capture_output=True, text=True)
            if result.returncode != 1 or error not in result.stderr:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
