#!/usr/bin/env python3
"""Compare original paired-checker inputs with stock Lem before code generation."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from check import URL, fetch, run

CASES = b"""
module
import Lean.Data.Json
import Silmaril.Logic.Lem.CrossTarget.Patterns.Tests
meta import Silmaril.Logic.Lem.CrossTarget.Patterns.Tests
import Silmaril.Logic.Lem.CrossTarget.Unused.Tests
meta import Silmaril.Logic.Lem.CrossTarget.Unused.Tests
open Silmaril.Logic.Lem.CrossTarget
#eval IO.println (Lean.toJson ((Patterns.Tests.cases.map fun (ss, stock, _) =>
  (ss, [stock,stock,stock,stock])) ++ Unused.Tests.cases)).compress
"""


def replay(work, src):
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.CrossTarget.Patterns.Tests",
        "+Silmaril.Logic.Lem.CrossTarget.Unused.Tests")
    batches = json.loads(run("lake", "env", "lean", "-DwarningAsError=true", "--stdin", input=CASES))
    modes = [[], ["-hol"], ["-isa"], ["-hol", "-isa"]]
    for index, (batch, results) in enumerate(batches):
        folder = work / str(index)
        folder.mkdir()
        inputs = []
        for name, source in batch:
            if Path(name).name != name or not name.endswith(".lem"):
                raise ValueError(name)
            (folder / name).write_bytes(source.encode("utf-8"))
            inputs.extend(["-i", name])
        for flags, ok in zip(modes, results, strict=True):
            p = subprocess.run([src / "bin/lem", "-wl", "ign", *flags, *inputs], cwd=folder,
                               env=dict(os.environ, LEMLIB=str(src / "library")),
                               capture_output=True, text=True)
            if p.returncode != int(not ok) or (not ok and "Type error" not in p.stderr):
                raise SystemExit(f"case {index}, flags {flags}, expected {ok}\n{p.stderr}")
        if set(p.name for p in folder.iterdir()) != {name for name, _ in batch}:
            raise SystemExit(f"unexpected generated files for case {index}")
    print(f"{len(batches)} unchanged batches checked by Standard and paired checks, "
          f"{len(modes) * len(batches)} stock Lem source checks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path, help="optional local Lem repository")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, str(args.repository.resolve()) if args.repository else URL)
        run("make", "bin/lem", cwd=src)
        replay(work, src)
