#!/usr/bin/env python3
"""Check native 140 and reject mutations of the typed normalization or join."""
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
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "tools/cerberus-bmc/CheckCoClock140.lean"]
    subprocess.run([*cmd, *files], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        for label, part, old, new in (
            ("missing negation", 2, "(not 8015 8001)", "(and 8015 8001 8001)"),
            ("swapped strict operands", 0, "(5808 bool (app (op lt (int int) bool) (1195 1186)))",
             "(5808 bool (app (op lt (int int) bool) (1186 1195)))"),
            ("non-strict original comparison", 0, "(5808 bool (app (op lt (int int) bool) (1195 1186)))",
             "(5808 bool (app (op le (int int) bool) (1195 1186)))"),
            ("swapped normalized operands", 2, "(co-clock-mul 7999 272 1195)\n(co-clock-add 8000 1186 7999)",
             "(co-clock-mul 7999 272 1186)\n(co-clock-add 8000 1195 7999)"),
            ("wrong multiplier literal", 2, "(co-clock-mul 7999 272 1195)", "(co-clock-mul 7999 17 1195)"),
            ("wrong comparison literal", 2, "(co-clock-le 8001 8000 17)", "(co-clock-le 8001 8000 272)"),
            ("reordered native join", 2, "(mp 141 159)", "(mp 159 141)"),
            ("omitted slot 1002 input", 2, "(node 145 5811 (asserted))\n", ""),
        ):
            text = files[part].read_text(encoding="ascii")
            if text.count(old) != 1:
                raise ValueError(f"expected one {old!r}")
            changed = Path(tmp) / names[part]
            changed.write_text(text.replace(old, new), encoding="ascii")
            args = [changed if i == part else f for i, f in enumerate(files)]
            result = subprocess.run([*cmd, *args], capture_output=True, text=True)
            if result.returncode != 1 or "rejected scoped replay" not in result.stderr:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
