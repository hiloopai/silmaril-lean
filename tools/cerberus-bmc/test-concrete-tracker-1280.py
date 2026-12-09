#!/usr/bin/env python3
"""Check the closed tracker source consumed by native parent 2."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path, help="directory containing split dag/asserted/table")
    args = parser.parse_args()
    files = {n: args.packet / n for n in ("dag", "asserted", "table")}
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run",
           "tools/cerberus-bmc/CheckConcreteTracker1280.lean"]
    subprocess.run([*cmd, *map(str, files.values())], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        for label, part, old, new, reason in (
            ("omitted tracker row", "table", "(node 1280 7506 (asserted))\n", "", "1280 dependency"),
            ("wrapper masquerading as tracker", "table", "(node 1280 7506 (asserted))",
             "(node 1280 7572 (asserted))", "scoped replay"),
        ):
            wire = files[part].read_text(encoding="ascii")
            if wire.count(old) != 1:
                raise ValueError(f"expected one {old!r}")
            changed = Path(tmp) / part
            changed.write_text(wire.replace(old, new), encoding="ascii")
            result = subprocess.run([*cmd, *(str(changed if n == part else f) for n, f in files.items())],
                                    capture_output=True, text=True)
            if result.returncode != 1 or f"rejected {reason}" not in result.stderr:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
