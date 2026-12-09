#!/usr/bin/env python3
"""Check the supported 54 frontier and reject changes to local or clause identity."""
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
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "tools/cerberus-bmc/CheckEvent54Frontier.lean"]
    subprocess.run([*cmd, *files], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        for label, part, old, new, reason in (
            ("same tester at a different ordinal", 2, "(node 57 7601 (bool-hypothesis))",
             "(node 157 7601 (bool-hypothesis))", "Event-54 frontier"),
            ("other tester at the exact ordinal", 2, "(node 57 7601 (bool-hypothesis))",
             "(node 57 7604 (bool-hypothesis))", "Event-54 frontier"),
            ("open local selected as closed goal", 2, "(goal 13)", "(goal 57)", "scoped replay"),
            ("reordered clause premises", 2, "(split-prop 60 61 64)",
             "(split-prop 60 64 61)", "Event-54 frontier"),
            ("omitted guard input", 2, "(node 62 1315 (asserted))\n", "", "scoped replay"),
            ("sidecar substitutes the conflict", 3, "(frontier 54 7602 7601 55)",
             "(frontier 54 7602 7601 347)", "Event-54 frontier"),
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
