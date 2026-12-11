#!/usr/bin/env python3
"""Compare original paired-checker inputs with stock Lem and inspect emitted assertions and pattern exports."""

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
import Silmaril.Logic.Lem.Pattern.Source.Whole.PolymorphicTests
meta import Silmaril.Logic.Lem.Pattern.Source.Whole.PolymorphicTests
import Silmaril.Logic.Lem.Pattern.Source.Whole.PhantomTests
meta import Silmaril.Logic.Lem.Pattern.Source.Whole.PhantomTests
import Silmaril.Logic.Lem.Directives.Linker.Forward.Tests
meta import Silmaril.Logic.Lem.Directives.Linker.Forward.Tests
import Silmaril.Logic.Lem.Directives.Linker.Sized.Tests
meta import Silmaril.Logic.Lem.Directives.Linker.Sized.Tests
open Silmaril.Logic.Lem.CrossTarget
open Silmaril.Logic.Lem.Pattern.Source.Whole
def patterns := (PolymorphicTests.cases ++ PhantomTests.cases).map fun (ss, ok) =>
  (ss, [ok,ok,ok,ok])
def ordinary := patterns ++ (Patterns.Tests.cases.map fun (ss, stock, _) =>
  (ss, [stock,stock,stock,stock])) ++ Unused.Tests.cases
open Silmaril.Logic.Lem.Directives.Linker
def promises := Whole.PromiseTests.cases ++ Forward.Tests.cases ++ Sized.Tests.cases
#eval IO.println (Lean.toJson (ordinary, promises)).compress
"""


def check_assertions(folder, name, bodies):
    stem = Path(name).stem
    hol_text = (folder / (stem + "AuxiliaryScript.sml")).read_text()
    isa_text = (folder / (stem.capitalize() + "Auxiliary.thy")).read_text()
    h = re.findall(r'lem_assertion\s+"([^"]+)"\s+``([^`]+)``', hol_text)
    i = re.findall(r'lemma (\w+)\s*:\s*"\s*(.*?)\s*"', isa_text)
    if h != [(k, v) for k, v, _ in bodies] or i != [(k, v) for k, _, v in bodies]:
        raise SystemExit(f"unexpected printed assertions in {name}: {h}, {i}")


def emitted(folder, src, inputs, isa):
    name = inputs[-1]
    run(src / "bin/lem", "-wl", "ign", "-hol", "-isa", *inputs[:-2], name, cwd=folder,
        env=dict(os.environ, LEMLIB=str(src / "library")))
    check_assertions(folder, name, [("p", "T", isa)])


def print_pair(work, src, folder):
    """Check both stock printers separately from the source schemes."""
    output = work / "printed"
    output.mkdir()
    run(src / "bin/lem", "-wl", "ign", "-hol", "-isa", "-outdir", output,
        "pair.lem", "client.lem", cwd=folder, env=dict(os.environ, LEMLIB=str(src / "library")))
    for name, fragments in {
        "pairScript.sml": ["(f,g) =", "f ()", "f T"],
        "clientScript.sml": ["pair$g F"],
        "Pair.thy": ["definition (f,g)", "f ()", "f True"],
        "Client.thy": ["Pair.g False"],
    }.items():
        printed = (output / name).read_text(encoding="utf-8")
        if not all(term in printed for term in fragments):
            raise SystemExit(f"unexpected printed pattern uses in {name}")


def replay(work, src):
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.CrossTarget.Patterns.Tests",
        "+Silmaril.Logic.Lem.CrossTarget.Unused.Tests", "+Silmaril.Logic.Lem.Directives.Linker.Whole.PromiseTests",
        "+Silmaril.Logic.Lem.Pattern.Source.Whole.PolymorphicTests",
        "+Silmaril.Logic.Lem.Pattern.Source.Whole.PhantomTests",
        "+Silmaril.Logic.Lem.Directives.Linker.Forward.Tests", "+Silmaril.Logic.Lem.Directives.Linker.Sized.Tests")
    ordinary, promises = json.loads(run("lake", "env", "lean", "-DwarningAsError=true", "--stdin", input=CASES))
    batches = ordinary + promises
    pending = {("exact.lem",): "True", ("branch.lem",): "False", ("shadow.lem",): "True",
               ("base.lem", "client.lem"): "False", ("sizes.lem",): "True"}
    phantom = ("demo.lem", "usepair.lem")
    assertion_count = 2 * len(pending)
    seen_phantom = False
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
        names = tuple(name for name, _ in batch)
        # Both pattern clients must retain the complete schemes in all modes.
        if index == 0 or names == phantom:
            inputs.insert(0, "-print_env")
            expected = ["val f : forall 'a 'b. 'a -> 'a", "val g : forall 'a 'b. 'b -> 'b"]
            expected += (["val a : forall 'a. unit", "val b : forall 'a. bool", "val c : forall 'a. bool"]
                         if index == 0 else ["val u : forall 'a. unit", "val nested : forall 'a 'b. bool"])
        for flags, ok in zip(modes, results, strict=True):
            p = subprocess.run([src / "bin/lem", "-wl", "ign", *flags, *inputs], cwd=folder,
                               env=dict(os.environ, LEMLIB=str(src / "library")),
                               capture_output=True, text=True)
            if p.returncode != int(not ok) or (not ok and "Type error" not in p.stderr):
                raise SystemExit(f"case {index}, flags {flags}, expected {ok}\n{p.stderr}")
            if index == 0 or names == phantom:
                printed = [line.strip() for line in p.stdout.splitlines() if line.strip().startswith("val ")]
                if printed != expected:
                    raise SystemExit(f"unexpected pattern schemes for {flags}: {printed}")
        if set(p.name for p in folder.iterdir()) != {name for name, _ in batch}:
            raise SystemExit(f"unexpected generated files for case {index}")
        if names == phantom:
            run(src / "bin/lem", "-wl", "ign", "-hol", "-isa", *names, cwd=folder,
                env=dict(os.environ, LEMLIB=str(src / "library")))
            check_assertions(folder, "demo.lem", [("p", "f T", "f True")])
            check_assertions(folder, "usepair.lem", [
                ("q", "f (g T)", "f (g True)"), ("r", "f (f F)", "f (f False)")])
            seen_phantom = True
            assertion_count += 6
        if index >= len(ordinary) and names in pending:
            emitted(folder, src, inputs, pending.pop(names))
    if not seen_phantom:
        raise SystemExit("missing polymorphic assertion samples")
    if pending:
        raise SystemExit(f"missing assertion samples: {sorted(pending)}")
    print_pair(work, src, work / "0")
    print(f"{len(batches)} unchanged batches checked by the Lean regression suites, "
          f"{len(modes) * len(batches)} stock Lem source checks, {assertion_count} printed assertion bodies, both pattern printers")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path, help="optional local Lem repository")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, str(args.repository.resolve()) if args.repository else URL)
        run("make", "bin/lem", cwd=src)
        replay(work, src)
