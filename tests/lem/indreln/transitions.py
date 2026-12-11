#!/usr/bin/env python3
"""Certify the original PPC transition clauses and their final predicate law in Lean."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import HERE, REV, ROOT, URL, fetch, run
from checkpoint import compiled_standard
from coverage import driver_environment, reference
from ppc_storage import PPC

# Names of the Lean proofs, original root modules and full raw file hashes.
SOURCES = {
    "Storage": ("machineDefStorageSubsystem", "7453e56c9aa5046147843eff0f9e44d2c00b9c0fcfa7d36e4c4b9c77f18590f1"),
    "Thread": ("machineDefThreadSubsystem", "867238eb7840d0592659eebbd7cd500b54b397508cde2c1c2d0a90d4143c8ce8"),
    "System": ("machineDefSystem", "43effd1052e48f0c4a2c884d813cf847ca0511b1d92ddc5acb7ae2e559f2c469"),
}


def inputs(work, src, name):
    stem, digest = SOURCES[name]
    filename = f"{PPC}/{stem}.lem"
    original = (src / filename).read_bytes()
    if sha256(original).hexdigest() != digest:
        raise ValueError(f"expected {filename} from rems-project/lem at {REV}")
    depth = 120000 if name == "Storage" else 200000
    text = json.dumps(original.decode("utf-8"), ensure_ascii=False)
    (work / f"{name}Input.lean").write_text(f"""module
public import Silmaril.Logic.Lem.Shallow.Notation

@[expose] public section
namespace {name}Rules
open Silmaril.Logic.Lem
open scoped Shallow
set_option maxRecDepth {depth}

def file := lem_ast% "{filename}" {text}

end {name}Rules
""", encoding="utf-8")
    (work / f"{name}Parse.lean").write_text(f"""module
public import {name}Input
public import Silmaril.Logic.Lem.Shallow.Replay
import all Silmaril.Logic.Lem.Shallow.Replay
meta import Lean.Util.CollectAxioms

@[expose] public section
namespace {name}Rules
open Silmaril.Logic.Lem
open scoped Shallow
set_option maxRecDepth {depth}
set_option maxHeartbeats 2000000
set_option Elab.async false

lem_file parsed "{filename}" => {text} using file

run_elab do
  for ax in ← Lean.collectAxioms ``parsed.parse do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
end {name}Rules
""", encoding="utf-8")


def acknowledgement(work, src, env, lean):
    """Take the complete set of imports from the pinned compiler."""
    from example_adapters import SYSTEM, owner

    run("make", "bin/lem", cwd=src)
    report, _ = reference(src, SYSTEM, "isabelle")
    if not report.get("emitted") or len(set(report["modules"])) != 37:
        raise ValueError(f"unexpected Isabelle System closure: {report}")
    files = {owner(path): path.relative_to(src).as_posix()
             for folder in ("library", PPC) for path in (src / folder).glob("*.lem")}
    paths = [files[n] for n in report["modules"]]
    paths.remove(SYSTEM)
    subprocess.run([*lean, *compiled_standard(work), "--run", HERE / "indreln/Ack.lean",
                    src, SYSTEM, *paths], cwd=ROOT, env=env, check=True)


def certify(work, remote, name):
    src = fetch(work, remote)
    if name != "Ack":
        inputs(work, src, name)
    roots = ["Shallow.Replay", "Shallow.Standard", "Indreln.Source.Syntax.Thms", "Datatype.Adapter.Standard.Thms",
             "Pattern.Partial.Standard", "Elaboration.Unavailable.Signatures.Thms"]
    helpers = ["PPC"]
    if name != "Storage":
        roots.append("Recursion.Spine.Search.Adapter")
        helpers.append("Transitions")
    if name in ("Thread", "Ack"):
        helpers.append("Acknowledge")
    if name == "Ack":
        roots.append("Indreln.Source.Coverage.Inputs.Thms")
    subprocess.run(["lake", "build", "--wfail", *("+Silmaril.Logic.Lem." + t for t in roots)],
                   cwd=ROOT, check=True)
    env = driver_environment(work, coverage=True, ppc=name == "Ack")
    lean = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true"]
    outdir = work / "tests/lem/indreln"
    outdir.mkdir(parents=True, exist_ok=True)
    for helper in helpers:
        subprocess.run([*lean, "-o", outdir / f"{helper}.olean", HERE / f"indreln/{helper}.lean"],
                       cwd=ROOT, env=env, check=True)
    if name == "Ack":
        return acknowledgement(work, src, env, lean)
    for part in (name + "Input", name + "Parse"):
        print(f"Checking {part}", flush=True)
        subprocess.run([*lean, f"--root={work}", "-o", work / f"{part}.olean", work / f"{part}.lean"],
                       cwd=ROOT, env=env, check=True)
    subprocess.run([*lean, "-o", outdir / f"{name}.olean", HERE / f"indreln/{name}.lean"],
                   cwd=ROOT, env=env, check=True)
    subprocess.run(["lake", "env", "leanchecker", f"tests.lem.indreln.{name}"],
                   cwd=ROOT, env=env, check=True)
    print(f"Certified the original {name} clauses and their predicate laws under the stated Isabelle policy.")
    print("The mutated premise admits no positive link.")


def main(name=None):
    parser = argparse.ArgumentParser(description=__doc__)
    if name is None:
        parser.add_argument("source", choices=[*SOURCES, "Ack"])
    parser.add_argument("repository", nargs="?", type=Path, help="local Lem Git repository")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        certify(Path(tmp), str(args.repository.resolve()) if args.repository else URL, name or args.source)


if __name__ == "__main__":
    main()
