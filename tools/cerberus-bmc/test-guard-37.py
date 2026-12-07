#!/usr/bin/env python3
"""Replay the same-wire 13/37 slice; reject alternate typed guard and proof wiring."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path, help="directory containing split dag/asserted/table")
    packet = parser.parse_args().packet
    files = {name: packet / name for name in ("dag", "asserted", "table")}
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "tools/cerberus-bmc/CheckGuard37.lean"]
    subprocess.run([*cmd, *files.values()], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        for label, part, old, new, reason in (
            ("different same-sort event", "dag",
             "(1172 bool (app (uf x677561726421313632 ((dt x4576656e74)) bool) (661)))",
             "(1172 bool (app (uf x677561726421313632 ((dt x4576656e74)) bool) (658)))", "guard-37 endpoint"),
            ("reversed unit parents", "table", "(propositional 38 41)",
             "(propositional 41 38)", "guard-37 endpoint"),
            ("same formula at wrong local ordinal", "table",
             "(node 41 359 (bool-hypothesis))\n(node 37 7592 (propositional 38 41))",
             "(node 42 359 (bool-hypothesis))\n(node 37 7592 (propositional 38 42))", "guard-37 endpoint"),
            ("skipped native clause", "table", "(propositional 38 41)",
             "(propositional 40 41)", "guard-37 endpoint"),
            ("open row selected as closed goal", "table", "(goal 13)", "(goal 37)", "scoped replay"),
        ):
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
