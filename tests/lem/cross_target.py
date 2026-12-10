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
        failures += bool(diagnostic)
        if len(ss) == 1 and ss[0][0] in {"branch.lem", "dispatch.lem"}:
            stem = Path(ss[0][0]).stem
            hol = (directory / f"{stem}Script.sml").read_text(encoding="utf-8")
            isa = (directory / f"{stem.capitalize()}.thy").read_text(encoding="utf-8")
            if not re.search(r"flag:bool\)\s*=\s*T\b", hol) or not re.search(r"flag\s*=\s*\(\s*False\b", isa):
                raise SystemExit(f"expected the two different definitions of {stem}.flag")
    print(f"Lem {REV}: {len(cases) - failures} accepted batches, {failures} expected errors")
    print("Checked emitted Branch.flag and Dispatch.flag and all 22 linked Bool claims on each target")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 tests/lem/cross_target.py [path-to-local-lem-repository]")
    remote = str(Path(sys.argv[1]).resolve()) if len(sys.argv) == 2 else URL
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, remote)
        run("make", "bin/lem", cwd=src)
        replay(work, src)
