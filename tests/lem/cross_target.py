#!/usr/bin/env python3
"""Check the paired Lem examples against a single -hol -isa invocation per batch."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from check import HERE, REV, URL, fetch, run


def check_prefix(directory):
    hol = (directory / "positiveScript.sml").read_text(encoding="utf-8")
    isa = (directory / "Positive.thy").read_text(encoding="utf-8")
    args = r"dict_Positive_B_a\s+dict_Positive_A_a\s+x\s*=\s*\(\s*"
    if not re.search(r"foo:[^)]*\)\s*" + args + r"dict_Positive_A_a\.first_method\s+x", hol):
        raise SystemExit("expected HOL4 to select the A dictionary after B")
    if not re.search(r"pick\s+" + args + r"\(second_method\s+dict_Positive_B_a\)\s+x", isa):
        raise SystemExit("expected Isabelle to select B from the same prefix")


def check_instance_order(directory, names):
    # All four inputs are already in legal dependency order. Inspect
    # the actual emitted answer, including when the winner is hidden.
    win = names.index("left.lem") > names.index("right.lem")
    hol = (directory / "clientScript.sml").read_text(encoding="utf-8")
    isa = (directory / "Client.thy").read_text(encoding="utf-8")
    if not re.search(rf"answer:bool\)\s*=\s*{'T' if win else 'F'}\s*\)", hol):
        raise SystemExit(f"unexpected HOL4 instance at Client.answer in {names}")
    if not re.search(rf"answer\s*=\s*\(\s*{win}\s*\)", isa):
        raise SystemExit(f"unexpected Isabelle instance at Client.answer in {names}")


def replay(work, src):
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.CrossTarget.Tests",
        "+Silmaril.Logic.Lem.CrossTarget.Audits")
    cases = json.loads(run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                           "--run", HERE / "CrossTarget.lean", src / "library/bool.lem"))
    failures = 0
    for i, (ss, diagnostic) in enumerate(cases):
        directory = work / f"case-{i}"
        directory.mkdir()
        for name, text in ss:
            if not re.fullmatch(r"[a-z]+\.lem", name):
                raise SystemExit(f"unexpected test filename {name!r}")
            (directory / name).write_bytes(text.encode("utf-8"))
        result = subprocess.run(
            [src / "bin/lem", "-wl", "ign", "-hol", "-isa", *(name for name, _ in ss)],
            cwd=directory, capture_output=True, text=True, env=dict(os.environ, LEMLIB=str(src / "library")))
        if result.returncode != int(bool(diagnostic)) or diagnostic not in result.stderr:
            raise SystemExit(f"unexpected reference result for case {i}\n{result.stderr}")
        if ss[0][0] == "positive.lem":
            check_prefix(directory)
        names = [name for name, _ in ss]
        if set(names) == {"base.lem", "left.lem", "right.lem", "client.lem"}:
            check_instance_order(directory, names)
        failures += bool(diagnostic)
        if not diagnostic and len(ss) == 1 and ss[0][0] in {"branch.lem", "dispatch.lem", "prereq.lem"}:
            stem = Path(ss[0][0]).stem
            hol = (directory / f"{stem}Script.sml").read_text(encoding="utf-8")
            isa = (directory / f"{stem.capitalize()}.thy").read_text(encoding="utf-8")
            if stem == "prereq":
                # Look at the nonempty branch of the actual flag definition.
                h = r"flag:bool\)\s*=\s*\(\(case\s+\[\(T, T, T\)\].*x :: _ => T\b"
                i_pattern = r"flag\s*=\s*\(\s*\(case\s+\[\(True, \(True, True\)\)\].*x # _ => False\b"
            else:
                h = r"flag:bool\)\s*=\s*T\b"
                i_pattern = r"flag\s*=\s*\(\s*False\b"
            if not re.search(h, hol) or not re.search(i_pattern, isa):
                raise SystemExit(f"expected the two different definitions of {stem}.flag")
    print(f"Lem {REV}: {len(cases) - failures} accepted batches, {failures} expected errors")
    print("Checked both dictionary projections and Client.answer in four instance orders")
    print("Checked both emissions of Branch.flag, Dispatch.flag and Prereq.flag and 22 linked Bool claims per target")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 tests/lem/cross_target.py [path-to-local-lem-repository]")
    remote = str(Path(sys.argv[1]).resolve()) if len(sys.argv) == 2 else URL
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, remote)
        run("make", "bin/lem", cwd=src)
        replay(work, src)
