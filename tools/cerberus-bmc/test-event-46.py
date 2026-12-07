#!/usr/bin/env python3
"""Check the scoped Event tester lemma and reject altered proof operands."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path, help="directory containing split dag/asserted/table")
    packet = parser.parse_args().packet
    files = {n: packet / n for n in ("dag", "asserted", "table")}
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "tools/cerberus-bmc/CheckEvent46.lean"]
    subprocess.run([*cmd, *files.values()], check=True)
    mutations = (
        ("different Event tester", "table", "(event-test 7596 3 1022)", "(event-test 7596 2 1022)",
         "scoped replay"),
        ("different same-sort RF argument", "dag",
         "(1022 (dt x4576656e74) (app (uf x72665f696e7621313535 ((dt x4576656e74)) (dt x4576656e74)) (664)))",
         "(1022 (dt x4576656e74) (app (uf x72665f696e7621313535 ((dt x4576656e74)) (dt x4576656e74)) (658)))",
         "Event-46 endpoint"),
        ("reordered conflict parents", "table", "(propositional 48 49 50)",
         "(propositional 49 48 50)", "Event-46 endpoint"),
        ("wrong local identity", "table", "(discharge-two 47 49 50)", "(discharge-two 47 50 49)",
         "scoped replay"),
        ("same formulas at wrong ordinals", "table",
         "(node 49 7599 (bool-hypothesis))\n(node 50 7596 (bool-hypothesis))\n"
         "(node 47 114 (propositional 48 49 50))\n(node 46 7600 (discharge-two 47 49 50))",
         "(node 149 7599 (bool-hypothesis))\n(node 150 7596 (bool-hypothesis))\n"
         "(node 47 114 (propositional 48 149 150))\n(node 46 7600 (discharge-two 47 149 150))",
         "Event-46 endpoint"),
        ("open conflict selected as closed", "table", "(goal 13)", "(goal 47)", "scoped replay"),
    )
    with tempfile.TemporaryDirectory() as tmp:
        for label, part, old, new, reason in mutations:
            text = files[part].read_text(encoding="ascii")
            if text.count(old) != 1:
                raise ValueError(f"expected one {old!r}")
            changed = Path(tmp) / part
            changed.write_text(text.replace(old, new), encoding="ascii")
            result = subprocess.run([*cmd, *(changed if n == part else f for n, f in files.items())],
                                    capture_output=True, text=True)
            if result.returncode != 1 or f"rejected {reason}" not in result.stderr:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
