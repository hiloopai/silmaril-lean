#!/usr/bin/env python3
"""Check the pinned Event coverage frontier without accepting its open rows."""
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
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "tools/cerberus-bmc/CheckEvent52Frontier.lean"]
    subprocess.run([*cmd, *files], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        for label, part, old, new, reason in (
            ("reordered conflict parents", 3, "53 114 54 310 311 344 345 346",
             "53 114 310 54 311 344 345 346", "Event-52 frontier"),
            ("missing open predecessor", 3, "(frontier 311 7605 7604 312)\n", "", "Event-52 frontier"),
            ("swapped lemma parent", 3, "(lemma 52 7614 53)", "(lemma 52 7614 55)", "Event-52 frontier"),
            ("same formula at wrong local ordinal", 2, "(node 310 7611 (bool-hypothesis))",
             "(node 312 7611 (bool-hypothesis))", "Event-52 frontier"),
            ("different same-sort tester operand", 2, "(event-test 7610 1 1022)",
             "(event-test 7610 1 664)", "Event-52 frontier"),
            ("different local tester ordinal", 2, "(event-test 7610 1 1022)",
             "(event-test 7610 0 1022)", "Event-52 frontier"),
            ("unproved 52 selected as closed goal", 2, "(goal 13)", "(goal 52)", "scoped replay"),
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
