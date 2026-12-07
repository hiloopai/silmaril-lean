#!/usr/bin/env python3
"""Check the Event-5 exclusion and reject changed support, wiring, and locals."""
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
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "tools/cerberus-bmc/CheckEvent346.lean"]
    subprocess.run([*cmd, *files], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        for label, part, old, new, reason in (
            ("reordered conflict parents", 2, "(split-prop 348 349 479)",
             "(split-prop 349 348 479)", "Event-346 endpoint"),
            ("different ordinal for identical tester", 2,
             "(node 479 7607 (bool-hypothesis))\n(node 347 114 (split-prop 348 349 479))",
             "(node 549 7607 (bool-hypothesis))\n(node 347 114 (split-prop 348 349 549))", "Event-346 endpoint"),
            ("different tester formula", 2, "(node 479 7607 (bool-hypothesis))",
             "(node 479 7604 (bool-hypothesis))", "scoped replay"),
            ("omitted slot 919", 2, "(node 447 4939 (asserted))\n", "", "scoped replay"),
            ("non-tautological rewrite conclusion", 2, "(node 472 7921 (split-prop))",
             "(node 472 1021 (split-prop))", "scoped replay"),
            ("ordinary 12-atom table in place of reduced splitting", 2, "(node 472 7921 (split-prop))",
             "(node 472 7921 (propositional))", "scoped replay"),
            ("open conflict selected as a goal", 2, "(goal 13)", "(goal 347)", "scoped replay"),
            ("sidecar claims an alternate conflict", 3, "(frontier 346 7608 7607 347)",
             "(frontier 346 7608 7607 312)", "Event-346 endpoint"),
        ):
            text = files[part].read_text(encoding="ascii")
            if text.count(old) != 1:
                raise ValueError(f"expected one {old!r}")
            changed = Path(tmp) / names[part]
            changed.write_text(text.replace(old, new), encoding="ascii")
            args = [changed if i == part else f for i, f in enumerate(files)]
            result = subprocess.run([*cmd, *args], capture_output=True, text=True)
            if result.returncode != 1 or f"rejected {reason}" not in result.stderr:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
