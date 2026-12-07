#!/usr/bin/env python3
"""Check the pinned scoped PNVI conflict and exact support of parent 1281."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path, help="directory containing split dag/asserted/table")
    args = parser.parse_args()
    dag, asserted, table = (args.packet / n for n in ("dag", "asserted", "table"))
    wire = table.read_text(encoding="ascii")
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run",
           "tools/cerberus-bmc/CheckParent1281.lean", str(dag), str(asserted)]
    subprocess.run([*cmd, str(table)], check=True)
    for line in ("(pnvi-null 7581)", "(node 1285 7582 (pnvi-hypothesis))",
                 "(node 1283 7584 (pnvi-trans-three 1196 1198 1284))",
                 "(node 1282 114 (pnvi-disjoint 1283))", "(node 1281 7585 (discharge-not 1282))"):
        if wire.count(line) != 1:
            raise ValueError(f"expected one {line!r}")
    with tempfile.TemporaryDirectory() as tmp:
        test = Path(tmp) / "table"
        for label, old, new in (
            ("missing asserted binding", "(node 1197 633 (asserted))\n", ""),
            ("missing asserted alias", "(node 1199 634 (asserted))\n", ""),
            ("wrong ordered chain", "(pnvi-trans-three 1196 1198 1284)", "(pnvi-trans-three 1198 1196 1284)"),
            ("non-constructor on null side", "(pnvi-disjoint 1283)", "(pnvi-disjoint 1196)"),
            ("wrong discharge assumption", "(not 7585 7582)", "(not 7585 7583)"),
            ("open conflict selected", "(goal 1281)", "(goal 1282)"),
        ):
            if wire.count(old) != 1:
                raise ValueError(f"expected one {old!r}")
            test.write_text(wire.replace(old, new), encoding="ascii")
            result = subprocess.run([*cmd, str(test)], capture_output=True, text=True)
            if result.returncode != 1 or "rejected scoped replay" not in result.stderr:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")
        original = dag.read_text(encoding="ascii")
        schema_roles = "(x6e756c6c5f706e7669) (x666e5f706e7669)"
        if original.count(schema_roles) != 1:
            raise ValueError("expected one null/function constructor pair")
        altered = Path(tmp) / "dag"
        altered.write_text(original.replace(schema_roles, "(x666e5f706e7669) (x6e756c6c5f706e7669)"),
                           encoding="ascii")
        result = subprocess.run([*cmd[:-2], str(altered), str(asserted), str(table)],
                                capture_output=True, text=True)
        if result.returncode != 1 or "rejected scoped replay" not in result.stderr:
            raise RuntimeError(f"wrong constructor ordinal: {result.returncode}: {result.stdout}{result.stderr}")
        print("rejected swapped null/function constructor ordinal")


if __name__ == "__main__":
    main()
