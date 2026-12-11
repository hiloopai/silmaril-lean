#!/usr/bin/env python3
"""Compare original paired-checker inputs with stock Lem and inspect emitted assertions."""

import argparse
import json
import os
from pathlib import Path
import re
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
import Silmaril.Logic.Lem.Directives.Linker.Whole.PromiseTests
meta import Silmaril.Logic.Lem.Directives.Linker.Whole.PromiseTests
import Silmaril.Logic.Lem.Directives.Linker.Forward.Tests
meta import Silmaril.Logic.Lem.Directives.Linker.Forward.Tests
open Silmaril.Logic.Lem.CrossTarget
def ordinary := (Patterns.Tests.cases.map fun (ss, stock, _) =>
  (ss, [stock,stock,stock,stock])) ++ Unused.Tests.cases
open Silmaril.Logic.Lem.Directives.Linker
#eval IO.println (Lean.toJson (ordinary, Whole.PromiseTests.cases ++ Forward.Tests.cases)).compress
"""


def emitted(folder, src, inputs, isa):
    name = inputs[-1]
    run(src / "bin/lem", "-wl", "ign", "-hol", "-isa", *inputs[:-2], name, cwd=folder,
        env=dict(os.environ, LEMLIB=str(src / "library")))
    stem = Path(name).stem
    hol_text = (folder / (stem + "AuxiliaryScript.sml")).read_text()
    isa_text = (folder / (stem.capitalize() + "Auxiliary.thy")).read_text()
    h = re.findall(r'lem_assertion\s+"p"\s+``([^`]+)``', hol_text)
    i = re.findall(r'lemma p\s*:\s*"\s*(.*?)\s*"', isa_text)
    if h != ["T"] or i != [isa]:
        raise SystemExit(f"unexpected printed assertion in {name}: {h}, {i}")


def replay(work, src):
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.CrossTarget.Patterns.Tests",
        "+Silmaril.Logic.Lem.CrossTarget.Unused.Tests", "+Silmaril.Logic.Lem.Directives.Linker.Whole.PromiseTests",
        "+Silmaril.Logic.Lem.Directives.Linker.Forward.Tests")
    ordinary, promises = json.loads(run("lake", "env", "lean", "-DwarningAsError=true", "--stdin", input=CASES))
    batches = ordinary + promises
    pending = {("exact.lem",): "True", ("branch.lem",): "False", ("base.lem", "client.lem"): "False"}
    printed = 2 * len(pending)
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
        names = tuple(name for name, _ in batch)
        if index >= len(ordinary) and names in pending:
            emitted(folder, src, inputs, pending.pop(names))
    if pending:
        raise SystemExit(f"missing assertion samples: {sorted(pending)}")
    print(f"{len(batches)} unchanged batches checked by the Lean regression suites, "
          f"{len(modes) * len(batches)} stock Lem source checks, {printed} printed assertion bodies")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path, help="optional local Lem repository")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, str(args.repository.resolve()) if args.repository else URL)
        run("make", "bin/lem", cwd=src)
        replay(work, src)
