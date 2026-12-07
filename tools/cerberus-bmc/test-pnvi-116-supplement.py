#!/usr/bin/env python3
"""Check the PNVI supplement and the three native rejection boundaries."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    p = parser.parse_args().packet
    wire = (p / "table").read_text(encoding="ascii")
    rows = {n: f"(node {n} {ref} (split-prop))" for n, ref in [(115, 8125), (127, 8120), (128, 8122)]}
    if any(wire.count(row) != 1 for row in rows.values()):
        raise ValueError("missing unique native boundary row")
    prefix = wire.split(rows[127])[0].rstrip()
    cases = (
        ("changed 127 attribution", rows[127], "(node 127 8120 (split-prop 126))"),
        ("reversed 115 equality", "(eq 8125 1339 8124)", "(eq 8125 8124 1339)"),
        ("wrong parent of 123", "(node 123 8123 (split-prop 124))", "(node 123 8123 (split-prop 125))"),
        ("reversed 122 parents", "(trans-two 123 129)", "(trans-two 129 123)"),
        ("wrong equality parent of 118", "(split-prop 119 110)", "(split-prop 119 122)"),
        ("wrong equality parent of 120", "(split-prop 121 122)", "(split-prop 121 110)"),
        ("reversed 116 parents", "(split-prop 117 118 120)", "(split-prop 117 120 118)"),
    )
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        baseline = out / "prefix.table"
        baseline.write_text(prefix + "))\n", encoding="ascii")
        isolated = []
        for n, row in rows.items():
            path = out / f"only{n}.table"
            path.write_text(prefix + "\n" + row + "))\n", encoding="ascii")
            isolated.append(path)
        cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run",
               "tools/cerberus-bmc/CheckPnvi116Supplement.lean", p / "dag", p / "asserted", baseline]
        args = [p / "typed.dag.event-coverage", *isolated]
        subprocess.run([*cmd, p / "table", *args], check=True)
        mutated = out / "full.table"
        for label, old, new in cases:
            if wire.count(old) != 1:
                raise ValueError(f"expected one {old!r}")
            mutated.write_text(wire.replace(old, new), encoding="ascii")
            result = subprocess.run([*cmd, mutated, *args], capture_output=True, text=True)
            if result.returncode != 1 or result.stderr.strip() != "rejected supplemental attachment":
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
