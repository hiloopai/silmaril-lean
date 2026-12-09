#!/usr/bin/env python3
"""Check the conditional 95 endpoint without accepting the native 95 wire."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("diagnostic_packet", type=Path)
    packet = parser.parse_args().diagnostic_packet
    original = (packet / "table").read_text(encoding="ascii")
    first = "\n(node 103 8099 (split-prop))"
    if original.count(first) != 1:
        raise ValueError("missing unique first unchecked row 103")
    checked = original.split(first)[0].rstrip() + "))\n"
    dag, asserted, sidecar = [packet / n for n in ("dag", "asserted", "typed.dag.event-coverage")]
    lean = ["lake", "env", "lean", "-DwarningAsError=true", "--run"]
    cmd = [*lean, "tools/cerberus-bmc/CheckPnvi95Supplement.lean", dag, asserted]
    cases = (
        ("changed 103 attribution", first, "\n(node 103 8099 (split-prop 102))", False),
        ("changed 103 equality orientation", "(eq 8099 1336 8098)", "(eq 8099 8098 1336)", True),
        ("changed 104 equality orientation", "(eq 8101 8098 8100)", "(eq 8101 8100 8098)", True),
        ("wrong parent of 98", "(split-prop 99)", "(split-prop 100)", False),
        ("reordered 97 parents", "(trans-two 98 106)", "(trans-two 106 98)", False),
        ("reordered 95 parents", "(split-prop 96 97)", "(split-prop 97 96)", False),
    )
    with tempfile.TemporaryDirectory() as tmp:
        before = Path(tmp) / "checked.table"
        after = Path(tmp) / "diagnostic.table"
        before.write_text(checked, encoding="ascii")
        after.write_text(original, encoding="ascii")
        subprocess.run([*cmd, before, after, sidecar], check=True)
        subprocess.run([*lean, "tools/cerberus-bmc/CheckPnvi103Boundary.lean", dag, asserted, before], check=True)
        through = Path(tmp) / "through103.table"
        through.write_text(original.split(first)[0] + first + "))\n", encoding="ascii")
        result = subprocess.run([*lean, "tools/cerberus-bmc/CheckPnvi94.lean", dag, asserted, through, sidecar],
                                capture_output=True, text=True)
        if result.returncode != 1 or "rejected scoped replay" not in result.stderr:
            raise RuntimeError(f"row 103 unexpectedly checked: {result.stdout}{result.stderr}")
        print("native prefix through 103 still rejected")
        for label, old, new, both in cases:
            if original.count(old) != 1 or (both and checked.count(old) != 1):
                raise ValueError(f"expected one {old!r}")
            before.write_text(checked.replace(old, new) if both else checked, encoding="ascii")
            after.write_text(original.replace(old, new), encoding="ascii")
            result = subprocess.run([*cmd, before, after, sidecar], capture_output=True, text=True)
            if result.returncode != 1 or "rejected supplemental attachment" not in result.stderr:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
