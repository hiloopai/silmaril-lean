#!/usr/bin/env python3
"""Check the shared Loaded_Int case split and the exact scoped discharge."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path, help="directory containing split dag/asserted/table")
    args = parser.parse_args()
    names = ("dag", "asserted", "table")
    files = {n: args.packet / n for n in names}
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "tools/cerberus-bmc/CheckCoverage1271.lean"]
    subprocess.run([*cmd, *(str(files[n]) for n in names)], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        for label, part, edits in (
            ("wrong same-sort scrutinee", "dag", [
                ("(419 bool (app (is x4c6f616465645f496e74 1) (416)))",
                 "(419 bool (app (is x4c6f616465645f496e74 1) (364)))")]),
            ("two tests of the same constructor", "dag", [
                ("(419 bool (app (is x4c6f616465645f496e74 1) (416)))",
                 "(419 bool (app (is x4c6f616465645f496e74 0) (416)))")]),
            ("wrong coverage parent", "table", [("(loaded-coverage 1273 1276)", "(loaded-coverage 1273 1273)")]),
            ("missing local assumption", "table", [("(node 1275 7591 (bool-hypothesis))\n", "")]),
            ("distinct local with the same formula", "table", [
                ("(node 1275 7591 (bool-hypothesis))", "(node 1275 7591 (bool-hypothesis))\n(node 1269 7591 (bool-hypothesis))"),
                ("(propositional 1279 1275)", "(propositional 1279 1269)")]),
            ("open conflict selected", "table", [("(goal 1271)", "(goal 1272)")]),
        ):
            wire = files[part].read_text(encoding="ascii")
            for old, new in edits:
                if wire.count(old) != 1:
                    raise ValueError(f"expected one {old!r}")
                wire = wire.replace(old, new)
            changed = Path(tmp) / part
            changed.write_text(wire, encoding="ascii")
            result = subprocess.run([*cmd, *(str(changed if n == part else files[n]) for n in names)],
                                    capture_output=True, text=True)
            if result.returncode != 1 or "rejected scoped replay" not in result.stderr:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
