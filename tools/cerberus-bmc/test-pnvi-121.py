#!/usr/bin/env python3
"""Check the two closed PNVI triangle leaves and reject altered clauses."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    p = parser.parse_args().packet
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run",
           "tools/cerberus-bmc/CheckPnvi121.lean", p / "dag", p / "asserted"]
    sidecar = p / "typed.dag.event-coverage"
    subprocess.run([*cmd, p / "table", sidecar], check=True)
    cases = (
        ("wrong 119 comparison", "(or 8109 8099 8101)", "(or 8109 8099 8084)"),
        ("reversed 121 equality", "(eq 8110 1490 8103)", "(eq 8110 8103 1490)"),
        ("reordered 121 disjuncts", "(or 8112 8111 8106)", "(or 8112 8106 8111)"),
        ("wrong 121 selector", "(pnvi-offset-triangle-ge 1490 8081)", "(pnvi-offset-triangle-ge 1478 8081)"),
    )
    with tempfile.TemporaryDirectory() as tmp:
        wire = Path(tmp) / "table"
        original = (p / "table").read_text(encoding="ascii")
        for label, old, new in cases:
            if original.count(old) != 1:
                raise ValueError(f"expected one {old!r}")
            wire.write_text(original.replace(old, new), encoding="ascii")
            result = subprocess.run([*cmd, wire, sidecar], capture_output=True, text=True)
            if result.returncode != 1 or result.stderr.strip() != "rejected scoped replay":
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
