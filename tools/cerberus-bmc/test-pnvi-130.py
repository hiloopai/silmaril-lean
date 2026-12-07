#!/usr/bin/env python3
"""Check the offset constructor/selector identity and its native symmetry."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    p = parser.parse_args().packet
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run",
           "tools/cerberus-bmc/CheckPnvi130.lean", p / "dag", p / "asserted"]
    sidecar = p / "typed.dag.event-coverage"
    subprocess.run([*cmd, p / "table", sidecar], check=True)
    cases = (
        ("constructor anchor", "(pnvi-address-ctor 8113 1358 8103)",
         "(pnvi-address-ctor 8113 1353 8103)", "rejected exact PNVI endpoint"),
        ("index anchor", "(pnvi-address-index 8114 1356 8113)",
         "(pnvi-address-index 8114 1351 8113)", "rejected exact PNVI endpoint"),
        ("constructor operand", "(pnvi-address-ctor 8113 1358 8103)",
         "(pnvi-address-ctor 8113 1358 8081)", "rejected scoped replay"),
        ("130 orientation", "(eq 8115 8103 8114)", "(eq 8115 8114 8103)", "rejected scoped replay"),
        ("129 native parent", "(node 129 8116 (symm 130))", "(node 129 8116 (symm 107))", "rejected scoped replay"),
    )
    with tempfile.TemporaryDirectory() as tmp:
        wire = Path(tmp) / "table"
        original = (p / "table").read_text(encoding="ascii")
        for label, old, new, expected in cases:
            if original.count(old) != 1:
                raise ValueError(f"expected one {old!r}")
            wire.write_text(original.replace(old, new), encoding="ascii")
            result = subprocess.run([*cmd, wire, sidecar], capture_output=True, text=True)
            if result.returncode != 1 or result.stderr.strip() != expected:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
