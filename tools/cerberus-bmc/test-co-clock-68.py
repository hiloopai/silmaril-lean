#!/usr/bin/env python3
"""Check native co-clock clauses and their ordered typed arithmetic operand."""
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
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "tools/cerberus-bmc/CheckCoClock68.lean"]
    subprocess.run([*cmd, *files], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        for label, old, new, reason in (
            ("wrong clock head at the same Int sort", "(co-clock-mul 7999 272 1195)",
             "(co-clock-mul 7999 272 1720)", "scoped replay"),
            ("malformed product orientation", "(co-clock-mul 7999 272 1195)",
             "(co-clock-mul 7999 1195 272)", "scoped replay"),
            ("wrong multiplier", "(co-clock-mul 7999 272 1195)",
             "(co-clock-mul 7999 17 1195)", "scoped replay"),
            ("wrong comparison literal", "(co-clock-le 8001 8000 17)",
             "(co-clock-le 8001 8000 272)", "scoped replay"),
            ("reversed comparison", "(co-clock-le 8001 8000 17)",
             "(co-clock-le 8001 17 8000)", "scoped replay"),
            ("swapped typed subtraction operands", "(co-clock-mul 7999 272 1195)\n(co-clock-add 8000 1186 7999)",
             "(co-clock-mul 7999 272 1186)\n(co-clock-add 8000 1195 7999)", "co-clock endpoint"),
            ("missing comparison occurrence in 71", "(or 8008 8007 4780 7662 7667 8001 8002 8003)",
             "(or 8008 8007 4780 7662 7667 8002 8003)", "scoped replay"),
        ):
            text = files[2].read_text(encoding="ascii")
            if text.count(old) != 1:
                raise ValueError(f"expected one {old!r}")
            changed = Path(tmp) / names[2]
            changed.write_text(text.replace(old, new), encoding="ascii")
            result = subprocess.run([*cmd, *files[:2], changed, files[3]], capture_output=True, text=True)
            if result.returncode != 1 or f"rejected {reason}" not in result.stderr:
                raise RuntimeError(f"{label}: {result.returncode}: {result.stdout}{result.stderr}")
            print(f"rejected {label}")


if __name__ == "__main__":
    main()
