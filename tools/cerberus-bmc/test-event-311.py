#!/usr/bin/env python3
"""Check the RF self-exclusion and reject changes to clock, locals, or support."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path, help="split dag/asserted/table with typed.dag.event-coverage")
    packet = parser.parse_args().packet
    names = ("dag", "asserted", "table", "typed.dag.event-coverage")
    files = [packet / name for name in names]
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "tools/cerberus-bmc/CheckEvent311.lean"]
    subprocess.run([*cmd, *files], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        for label, part, old, new, reason in (
            ("different same-profile clock on the le branch", 2,
             "(clock-le 7627 1720 1720)", "(clock-le 7627 1720 1698)", "scoped replay"),
            ("different strict clock operand", 0,
             "(1857 bool (app (op lt (int int) bool) (1720 1720)))",
             "(1857 bool (app (op lt (int int) bool) (1698 1720)))", "scoped replay"),
            ("unjustified reflexivity as a Boolean rewrite", 2,
             "(node 330 7630 (clock-le-refl))", "(node 330 7630 (propositional))", "scoped replay"),
            ("reordered conflict parents", 2,
             "(propositional 313 314 343)", "(propositional 313 343 314)", "Event-311 endpoint"),
            ("same formula at wrong local ordinal", 2,
             "(node 343 7604 (bool-hypothesis))\n(node 312 114 (propositional 313 314 343))",
             "(node 543 7604 (bool-hypothesis))\n(node 312 114 (propositional 313 314 543))", "Event-311 endpoint"),
            ("missing installed clock assertion", 2, "(node 322 1858 (asserted))\n", "", "scoped replay"),
            ("open conflict selected as closed goal", 2, "(goal 13)", "(goal 312)", "scoped replay"),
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
