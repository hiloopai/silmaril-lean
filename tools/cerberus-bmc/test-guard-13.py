#!/usr/bin/env python3
"""Check the exact slot-130 guarded rewrite in the native dependency cone."""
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
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "tools/cerberus-bmc/CheckGuard13.lean"]
    subprocess.run([*cmd, *(str(files[n]) for n in names)], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        for label, part, old, new, reason in (
            ("different same-sort pointer", "dag", "(407 bool (app (op eq ((dt x5074725f504e5649) (dt x5074725f504e5649)) bool) (406 294)))",
             "(407 bool (app (op eq ((dt x5074725f504e5649) (dt x5074725f504e5649)) bool) (406 293)))", "guard-13 endpoint"),
            ("different specified integer", "dag", "(221 int (int-lit 23))", "(221 int (int-lit 24))", "guard-13 endpoint"),
            ("reversed accepted parents", "table", "(propositional 14 15)", "(propositional 15 14)", "guard-13 endpoint"),
            ("rewire as single-parent shortcut", "table", "(propositional 14 15)", "(propositional 14)", "guard-13 endpoint"),
            ("missing asserted row", "table", "(node 14 411 (asserted))\n", "", "scoped replay"),
        ):
            wire = files[part].read_text(encoding="ascii")
            if wire.count(old) != 1:
                raise ValueError(f"expected one {old!r}")
            changed = Path(tmp) / part
            changed.write_text(wire.replace(old, new), encoding="ascii")
            result = subprocess.run([*cmd, *(str(changed if n == part else files[n]) for n in names)],
                                    capture_output=True, text=True)
            if result.returncode != 1 or f"rejected {reason}" not in result.stderr:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
