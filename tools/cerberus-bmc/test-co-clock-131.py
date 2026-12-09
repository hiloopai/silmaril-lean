#!/usr/bin/env python3
"""Check the native 131 cone and its typed and ordered negative controls."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    packet = parser.parse_args().packet
    names = ("dag", "asserted", "table", "typed.dag.event-coverage")
    files = [packet / name for name in names]
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "tools/cerberus-bmc/CheckCoClock131.lean"]
    subprocess.run([*cmd, *files], check=True)
    tests = (
        ("triangle equality orientation", "(not 8046 7573)", "(not 8046 1283)", "scoped replay"),
        ("triangle wrong clock", "(co-clock-zero-triangle 1195)", "(co-clock-zero-triangle 1186)", "scoped replay"),
        ("triangle wrong polarity", "(or 8047 8046 8041)", "(or 8047 7573 8041)", "scoped replay"),
        ("rewrite wrong clock head", "(co-clock-gt-not-le 1186)", "(co-clock-gt-not-le 1720)", "scoped replay"),
        ("rewrite wrong literal", "(co-clock-le-zero 8040 1186 17)", "(co-clock-le-zero 8040 1186 221)", "scoped replay"),
        ("rewrite wrong polarity", "(eq 8045 1284 8044)", "(eq 8045 1284 8040)", "scoped replay"),
        ("omitted slot 377", "(node 134 1284 (asserted))\n", "", "scoped replay"),
        ("omitted slot 376", "(node 139 1283 (asserted))\n", "", "scoped replay"),
        ("reordered MP", "(mp 134 135)", "(mp 135 134)", "scoped replay"),
        ("reordered 136 parents", "(split-prop 137 138)", "(split-prop 138 137)", "co-clock 131 endpoint"),
        ("reordered 131 parents", "(split-prop 132 133 136)", "(split-prop 132 136 133)", "co-clock 131 endpoint"),
    )
    with tempfile.TemporaryDirectory() as tmp:
        changed = Path(tmp) / "table"
        text = files[2].read_text(encoding="ascii")
        for label, old, new, stage in tests:
            if text.count(old) != 1:
                raise ValueError(f"expected one {old!r}")
            changed.write_text(text.replace(old, new), encoding="ascii")
            result = subprocess.run([*cmd, *files[:2], changed, files[3]], capture_output=True, text=True)
            if result.returncode != 1 or f"rejected {stage}" not in result.stderr:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
