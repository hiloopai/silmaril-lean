#!/usr/bin/env python3
"""Check attachment of the ordered wrapper, active tracker, and slot bindings."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path, help="directory containing split dag/asserted/table")
    args = parser.parse_args()
    files = {n: args.packet / n for n in ("dag", "asserted", "table")}
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run",
           "tools/cerberus-bmc/CheckTrackedAttachment.lean"]
    subprocess.run([*cmd, *map(str, files.values())], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        for label, part, old, new, reason in (
            ("wrong same-sort tracker", "dag", "x6e6567617465645f76637321313931",
             "x6e6567617465645f76637321313932", "tracked attachment"),
            ("reordered payload children", "dag", "(7508 7511 7513 7516 7517 7519 7522 7524",
             "(7511 7508 7513 7516 7517 7519 7522 7524", "tracked attachment"),
            ("wrapper offered as activation", "asserted", "(conclusion 7506) (tracker)",
             "(conclusion 7572) (tracker)", "scoped replay"),
        ):
            wire = files[part].read_text(encoding="ascii")
            if wire.count(old) != 1:
                raise ValueError(f"expected one {old!r}")
            mutated = Path(tmp) / part
            mutated.write_text(wire.replace(old, new), encoding="ascii")
            result = subprocess.run([*cmd, *(str(mutated if n == part else f) for n, f in files.items())],
                                    capture_output=True, text=True)
            if result.returncode != 1 or f"rejected {reason}" not in result.stderr:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
