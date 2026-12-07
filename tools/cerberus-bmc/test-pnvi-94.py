#!/usr/bin/env python3
"""Check native 94/96 and the address constructor/accessor cut."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    packet = parser.parse_args().packet
    files = [packet / n for n in ("dag", "asserted", "table", "typed.dag.event-coverage")]
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "tools/cerberus-bmc/CheckPnvi94.lean"]
    subprocess.run([*cmd, *files], check=True)
    tests = (
        ("same-sort wrong pointer", "(pnvi-pointer-address 8080 1338 294)", "(pnvi-pointer-address 8080 1338 631)", "exact PNVI endpoint"),
        ("same-head wrong anchor", "(pnvi-pointer-address 8080 1338 294)", "(pnvi-pointer-address 8080 1335 294)", "exact PNVI endpoint"),
        ("wrong accessor head", "(pnvi-address-index 8081 1356 8080)", "(pnvi-address-index 8081 1338 8080)", "scoped replay"),
        ("wrong pivot orientation", "(pnvi-difference-order 1478 1488 8081)", "(pnvi-difference-order 1488 1478 8081)", "scoped replay"),
        ("wrong inequality polarity", "(pnvi-index-ge 8084 8083 17)", "(pnvi-index-le 8084 8083 17)", "scoped replay"),
        ("reversed triangle equality", "(eq 8090 1488 8081)", "(eq 8090 8081 1488)", "scoped replay"),
        ("wrong ctor selector operand", "(pnvi-address-index 8095 1356 8093)", "(pnvi-address-index 8095 1356 8080)", "scoped replay"),
        ("missing ordered symmetry premise", "(node 107 8096 (pnvi-address-index-ctor 8081))\n", "", "scoped replay"),
    )
    with tempfile.TemporaryDirectory() as tmp:
        table = Path(tmp) / "table"
        original = files[2].read_text(encoding="ascii")
        for label, old, new, stage in tests:
            if original.count(old) != 1:
                raise ValueError(f"expected one {old!r}")
            table.write_text(original.replace(old, new), encoding="ascii")
            result = subprocess.run([*cmd, *files[:2], table, files[3]], capture_output=True, text=True)
            if result.returncode != 1 or f"rejected {stage}" not in result.stderr:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
