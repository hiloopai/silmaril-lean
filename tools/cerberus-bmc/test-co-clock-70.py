#!/usr/bin/env python3
"""Check the native consumer of 71 and reject altered support, paths or locals."""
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
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "tools/cerberus-bmc/CheckCoClock70.lean"]
    subprocess.run([*cmd, *files], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        for label, old, new, reason in (
            ("reordered native parents", "(split-prop 71 72 61 75 78)",
             "(split-prop 71 61 72 75 78)", "co-clock 70 endpoint"),
            ("reordered disjuncts", "(or 8014 8007 4780 8001)",
             "(or 8014 8001 4780 8007)", "co-clock 70 endpoint"),
            ("omitted EventType parent", "(split-prop 71 72 61 75 78)",
             "(split-prop 71 72 61 75)", "scoped replay"),
            ("omitted guard input from slot 395", "(node 73 1316 (asserted))\n", "", "scoped replay"),
            ("substituted strict comparison", "(or 8014 8007 4780 8001)",
             "(or 8014 8007 4780 5808)", "scoped replay"),
            ("independent local selected as goal", "(goal 13)", "(goal 57)", "scoped replay"),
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
