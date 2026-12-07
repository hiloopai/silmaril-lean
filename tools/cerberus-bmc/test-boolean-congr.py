#!/usr/bin/env python3
"""Exercise typed positional congruence on the four pinned native rows."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path, help="directory containing split dag/asserted/table")
    packet = parser.parse_args().packet
    files = [packet / name for name in ("dag", "asserted", "table")]
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "tools/cerberus-bmc/CheckBooleanCongr.lean"]
    subprocess.run([*cmd, *files], check=True)
    rule = "(bool-congr skip skip 223 224 225 226 227 228)"
    row = f"(node 222 7632 {rule})"
    mutations = (
        ("reordered native parents", rule, "(bool-congr skip skip 224 223 225 226 227 228)"),
        ("skip at a changed reference", rule, "(bool-congr skip skip skip 224 225 226 227 228)"),
        ("extra accepted parent", rule, "(bool-congr skip skip 223 224 225 226 227 228 228)"),
        ("wrong connective head", "(or 7630 ", "(and 7630 "),
        ("forward reference to a parent", "(node 223 7605 (propositional))\n",
         f"{row}\n(node 223 7605 (propositional))\n"),
        ("truth-table route over the unchanged atom cap", rule, "(propositional 223 224 225 226 227 228)"),
    )
    wire = files[-1].read_text(encoding="ascii")
    with tempfile.TemporaryDirectory() as tmp:
        changed = Path(tmp) / "table"
        for label, old, new in mutations:
            source = wire if label != "forward reference to a parent" else wire.replace(row + "\n", "")
            if source.count(old) != 1:
                raise ValueError(f"expected one {old!r}")
            changed.write_text(source.replace(old, new), encoding="ascii")
            result = subprocess.run([*cmd, *files[:-1], changed], capture_output=True, text=True)
            if result.returncode != 1 or "rejected scoped replay" not in result.stderr:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
