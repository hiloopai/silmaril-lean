#!/usr/bin/env python3
"""Run the checked co-clock sign clause and typed negative controls."""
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
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "tools/cerberus-bmc/CheckCoClock132.lean"]
    subprocess.run([*cmd, *files], check=True)
    tests = (
        ("reversed polarity", "(or 8043 8040 8042 8015)", "(or 8043 8040 8041 8015)"),
        ("unnegated difference", "(or 8043 8040 8042 8015)", "(or 8043 8040 8042 8001)"),
        ("swapped single clock operands", "(co-clock-le-zero 8040 1186 17)\n(co-clock-le-zero 8041 1195 17)",
         "(co-clock-le-zero 8040 1195 17)\n(co-clock-le-zero 8041 1186 17)"),
        ("swapped rule operands", "(co-clock-sign 1186 1195)", "(co-clock-sign 1195 1186)"),
        ("swapped comparison arguments", "(co-clock-le-zero 8040 1186 17)", "(co-clock-le-zero 8040 17 1186)"),
        ("wrong zero literal", "(co-clock-le-zero 8040 1186 17)", "(co-clock-le-zero 8040 1186 221)"),
        ("wrong multiplier literal", "(co-clock-mul 7999 272 1195)", "(co-clock-mul 7999 17 1195)"),
        ("wrong installed clock symbol", "(co-clock-le-zero 8040 1186 17)", "(co-clock-le-zero 8040 1720 17)"),
        ("wrong rule clock symbol", "(co-clock-sign 1186 1195)", "(co-clock-sign 1720 1195)"),
        ("wrong operator", "(co-clock-le-zero 8040 1186 17)", "(eq 8040 1186 17)"),
    )
    with tempfile.TemporaryDirectory() as tmp:
        changed = Path(tmp) / "table"
        text = files[2].read_text(encoding="ascii")
        for label, old, new in tests:
            if text.count(old) != 1:
                raise ValueError(f"expected one {old!r}")
            changed.write_text(text.replace(old, new), encoding="ascii")
            result = subprocess.run([*cmd, *files[:2], changed, files[3]], capture_output=True, text=True)
            if result.returncode != 1 or "rejected scoped replay" not in result.stderr:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
