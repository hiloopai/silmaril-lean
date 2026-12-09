#!/usr/bin/env python3
"""Check exact slot-1315 bound wiring and three typed counterexamples."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path, help="directory containing split dag/asserted")
    args = parser.parse_args()
    dag, asserted = (args.packet / n for n in ("dag", "asserted"))
    wire = dag.read_text(encoding="ascii")
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run",
           "tools/cerberus-bmc/CheckSlotBounds.lean"]
    subprocess.run([*cmd, str(dag), str(asserted)], check=True)

    min_code = "x5f5f616c6c6f635f6d696e2131"
    max_code = "x5f5f616c6c6f635f6d61782132"
    addr = "(1338 (dt x416464725f504e5649) (app (access x5074725f504e5649 0 1) (631)))"
    controls = (
        ("swap lower and upper UF roles", [
            (f"(7512 int (app (uf {min_code} (int) int) (7509)))",
             f"(7512 int (app (uf {max_code} (int) int) (7509)))"),
            (f"(7514 int (app (uf {max_code} (int) int) (7509)))",
             f"(7514 int (app (uf {min_code} (int) int) (7509)))"),
        ]),
        ("different same-sort pointer under get_addr", [(addr, addr.replace("(631)", "(530)"))]),
        ("different same-sort pointer under get_prov", [
            ("(7509 int (app (access x5074725f504e5649 0 0) (631)))",
             "(7509 int (app (access x5074725f504e5649 0 0) (530)))"),
        ]),
    )
    with tempfile.TemporaryDirectory() as tmp:
        for label, edits in controls:
            test = Path(tmp) / "dag"
            changed = wire
            for old, new in edits:
                if changed.count(old) != 1:
                    raise ValueError(f"expected one {old!r}")
                changed = changed.replace(old, new)
            test.write_text(changed, encoding="ascii")
            r = subprocess.run([*cmd, str(test), str(asserted)], capture_output=True, text=True)
            if r.returncode != 1 or "rejected wired pair 7513/7515" not in r.stderr:
                raise RuntimeError(f"{label}: {r.returncode}: {r.stdout}{r.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
