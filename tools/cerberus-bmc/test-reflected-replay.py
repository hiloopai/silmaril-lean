#!/usr/bin/env python3
"""Check computed replay support, and reject substitutions at the native tracker boundary."""

from pathlib import Path
import re
import subprocess
import sys
import tempfile


def main(dag, asserted, table):
    dag, asserted, table = (Path(x).resolve() for x in (dag, asserted, table))
    root = Path(__file__).resolve().parents[2]
    lean = ["lake", "env", "lean", "-DwarningAsError=true", "--run",
            "tools/cerberus-bmc/CheckReflectedReplay.lean"]

    def run(d, t, sources):
        return subprocess.run(lean + [str(d), str(asserted), str(t), "691", *sources],
                              cwd=root, text=True, capture_output=True, check=False)

    def reject(name, d, t, offered, message):
        r = run(d, t, offered)
        if r.returncode != 1 or r.stderr.strip() != message:
            raise SystemExit(f"{name}: expected {message!r}: {r.stdout}{r.stderr}")
        print(f"rejected {name}")

    offered = ["157", "167", "169"]
    r = run(dag, table, offered)
    if r.returncode or r.stdout.splitlines() != [
        "closed goal 691, ref 8108; computed reflected sources [167,157,169]",
        "effective tracker ref 7506: h6e6567617465645f76637321313931",
        "asserted reflection 9/55; tracking implication reflected: false",
    ]:
        raise SystemExit(r.stdout + r.stderr)
    print(r.stdout, end="")
    for missing in offered:
        # An unrelated asserted leaf cannot fill a missing required source.
        reject(f"missing slot {missing}", dag, table, [s for s in offered if s != missing] + ["145"],
               "missing computed asserted dependency")
    with tempfile.TemporaryDirectory() as d:
        changed = Path(d) / "mutant.sexp"
        data, n = re.subn(r"^\(node 704 536 \(asserted\)\)\n", "", table.read_text(), flags=re.MULTILINE)
        if n != 1:
            raise SystemExit("missing asserted proof row 704")
        changed.write_text(data)
        reject("removed checked asserted parent", dag, changed, offered, "rejected linked replay")
        data, n = re.subn(r"\(tracker 7506\)", "(tracker 113)", dag.read_text())
        if n != 1:
            raise SystemExit("missing tracker ref 7506")
        changed.write_text(data)
        reject("wrong same-sort tracker identity", changed, table, offered, "rejected linked replay")


if __name__ == "__main__":
    if len(sys.argv) != 4:
        raise SystemExit("usage: test-reflected-replay.py DAG ASSERTED TABLE")
    main(*sys.argv[1:])
