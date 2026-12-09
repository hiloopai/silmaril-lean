#!/usr/bin/env python3
"""Check the native PNVI comparison rewrite and location-test implication."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    packet = parser.parse_args().packet
    files = [packet / n for n in ("dag", "asserted", "table", "typed.dag.event-coverage")]
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "tools/cerberus-bmc/CheckPnvi82.lean"]
    subprocess.run([*cmd, *files], check=True)
    tests = (
        ("wrong GE orientation", "(pnvi-index-ge 8058 8049 17)", "(pnvi-index-le 8058 8049 17)", "scoped replay"),
        ("wrong ordered difference", "(pnvi-index-add 8049 1478 8048)", "(pnvi-index-add 8049 1488 8048)", "scoped replay"),
        ("wrong index head", "(pnvi-index-mul 8048 272 1488)", "(pnvi-index-mul 8048 272 1186)", "scoped replay"),
        ("wrong multiplier literal", "(pnvi-index-mul 8048 272 1488)", "(pnvi-index-mul 8048 17 1488)", "scoped replay"),
        ("wrong threshold literal", "(pnvi-index-ge 8058 8049 17)", "(pnvi-index-ge 8058 8049 145)", "scoped replay"),
        ("reversed equality", "(eq 8078 1543 8074)", "(eq 8078 8074 1543)", "scoped replay"),
        ("missing installed source", "(node 86 1543 (asserted))\n", "", "scoped replay"),
        ("reordered unit parents", "(split-prop 83 84)", "(split-prop 84 83)", "exact PNVI endpoint"),
    )
    with tempfile.TemporaryDirectory() as tmp:
        changed = Path(tmp) / "table"
        original = files[2].read_text(encoding="ascii")
        for label, old, new, stage in tests:
            if original.count(old) != 1:
                raise ValueError(f"expected one {old!r}")
            changed.write_text(original.replace(old, new), encoding="ascii")
            result = subprocess.run([*cmd, *files[:2], changed, files[3]], capture_output=True, text=True)
            if result.returncode != 1 or f"rejected {stage}" not in result.stderr:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
