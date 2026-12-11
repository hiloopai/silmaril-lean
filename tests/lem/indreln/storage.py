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
from check import HERE, REV, ROOT, URL, fetch
from coverage import driver_environment
from ppc_storage import ROOT as STORAGE

DIGEST = "7453e56c9aa5046147843eff0f9e44d2c00b9c0fcfa7d36e4c4b9c77f18590f1"


def inputs(work, src):
    original = (src / STORAGE).read_bytes()
    if sha256(original).hexdigest() != DIGEST:
        raise ValueError(f"expected {STORAGE} from rems-project/lem at {REV}")
    text = json.dumps(original.decode("utf-8"), ensure_ascii=False)
    (work / "StorageInput.lean").write_text(f"""module
public import Silmaril.Logic.Lem.Shallow.Notation

@[expose] public section
namespace StorageRules
open Silmaril.Logic.Lem
open scoped Shallow
set_option maxRecDepth 120000

def file := lem_ast% "{STORAGE}" {text}

end StorageRules
""", encoding="utf-8")
    (work / "StorageParse.lean").write_text(f"""module
public import StorageInput
public import Silmaril.Logic.Lem.Shallow.Replay
import all Silmaril.Logic.Lem.Shallow.Replay
meta import Lean.Util.CollectAxioms

@[expose] public section
namespace StorageRules
open Silmaril.Logic.Lem
open scoped Shallow
set_option maxRecDepth 120000
set_option maxHeartbeats 2000000
set_option Elab.async false

lem_file parsed "{STORAGE}" => {text} using file

run_elab do
  for ax in ← Lean.collectAxioms ``parsed.parse do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
end StorageRules
""", encoding="utf-8")


def certify(work, remote):
    inputs(work, fetch(work, remote))
    subprocess.run(["lake", "build", "--wfail", "+Silmaril.Logic.Lem.Shallow.Replay",
                    "+Silmaril.Logic.Lem.Shallow.Standard", "+Silmaril.Logic.Lem.Datatype.Adapter.Standard.Thms",
                    "+Silmaril.Logic.Lem.Pattern.Partial.Standard",
                    "+Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Thms"], cwd=ROOT, check=True)
    env = driver_environment(work, coverage=True)
    lean = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true"]
    for name in ("StorageInput", "StorageParse"):
        print(f"Checking {name}", flush=True)
        subprocess.run([*lean, f"--root={work}", "-o", work / f"{name}.olean", work / f"{name}.lean"],
                       cwd=ROOT, env=env, check=True)
    subprocess.run([*lean, HERE / "indreln/Storage.lean"], cwd=ROOT, env=env, check=True)
    print("Certified all 12 PPC clauses. In any checked Storage development they characterize the final predicate.")
    print("A recursive equality guard admits no positive link.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path, help="local Lem Git repository")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        certify(Path(tmp), str(args.repository.resolve()) if args.repository else URL)
