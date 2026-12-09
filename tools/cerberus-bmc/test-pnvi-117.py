#!/usr/bin/env python3
"""Check native 109/117 and reject typed shape and orientation mutations."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    packet = parser.parse_args().packet
    files = [packet / n for n in ("dag", "asserted", "table", "typed.dag.event-coverage")]
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "tools/cerberus-bmc/CheckPnvi117.lean"]
    subprocess.run([*cmd, *files], check=True)
    cases = (
        ("reversed 109 equality", "(eq 8098 1478 8081)", "(eq 8098 8081 1478)"),
        ("wrong 109 comparison", "(or 8100 8099 8084)", "(or 8100 8099 8101)"),
        ("commuted offset arguments", "(pnvi-index-offset 8103 145 8081)", "(pnvi-index-offset 8103 8081 145)"),
        ("wrong offset literal", "(pnvi-index-offset 8103 145 8081)", "(pnvi-index-offset 8103 78 8081)"),
        ("wrong multiplier", "(pnvi-index-offset-neg 8104 272 8103)", "(pnvi-index-offset-neg 8104 78 8103)"),
        ("wrong upper address", "(pnvi-index-offset-diff 8105 1490 8104)", "(pnvi-index-offset-diff 8105 1480 8104)"),
        ("wrong offset threshold", "(pnvi-index-offset-ge 8106 8105 17)", "(pnvi-index-offset-ge 8106 8105 145)"),
        ("unnegated upper bound", "(or 8108 8102 8107 8062)", "(or 8108 8102 8106 8062)"),
    )
    with tempfile.TemporaryDirectory() as tmp:
        table = Path(tmp) / "table"
        original = files[2].read_text(encoding="ascii")
        for label, old, new in cases:
            if original.count(old) != 1:
                raise ValueError(f"expected one {old!r}")
            table.write_text(original.replace(old, new), encoding="ascii")
            result = subprocess.run([*cmd, *files[:2], table, files[3]], capture_output=True, text=True)
            if result.returncode != 1 or "rejected scoped replay" not in result.stderr:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
