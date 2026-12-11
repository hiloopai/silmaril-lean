#!/usr/bin/env python3
"""Kernel-check the four polymorphic claims of the complete pinned Maybe import closure."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from check import REV, ROOT, URL, fetch

HASHES = {
    "bool": "f24f9e77794238ec8c37323348810fdb1c5e6aa87a9131e8f5912320af7e35db",
    "basic_classes": "5a0f9abe297be8ea1b7922014cacba9754ea9d7e32e3347d208be671e7bc6c79",
    "function": "9026f7685c436069388d85d325e280d1c2775232a58d98f9489994c383c787e0",
    "maybe": "c77455792cf7a2f999809105126e886b3b79847ece2e6b9b7c069f11ec0e3340",
}


def generate(work, library):
    ast = """module

public import Silmaril.Logic.Lem.Shallow.Notation
open Silmaril.Logic.Lem Shallow
@[expose] public section
namespace AST
set_option maxRecDepth 65536
"""
    for name, digest in HASHES.items():
        data = (library / (name + ".lem")).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise SystemExit(f"{name}.lem differs from rems-project/lem {REV}")
        literal = 'r###"' + data.decode("utf-8") + '"###'
        ast += f'def f{name} := lem_ast% "{name}.lem" {literal}\n'
        (work / f"Input{name}.lean").write_text(f"""module
public import AST
import all Silmaril.Logic.Lem.Shallow.Replay
open Silmaril.Logic.Lem.Shallow
@[expose] public section
set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 2000000
lem_file cert_{name} "{name}.lem" => {literal} using AST.f{name}
""")
    ast += "def inputs := [fbool, fbasic_classes, ffunction, fmaybe]\nend AST\n"
    (work / "AST.lean").write_text(ast)
    for name in ("Whole", "Original"):
        shutil.copyfile(HERE / f"{name}.lean", work / f"{name}.lean")
    for name, side in (("hol", "inl"), ("isabelle", "inr")):
        (work / f"{name.capitalize()}.lean").write_text(f"""module
public import Whole
import all Silmaril.Logic.Lem.Shallow.Standard
set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000
open Silmaril.Logic.Lem Shallow MaybeClaims.Whole
public theorem {name} : evidence .{name} (Or.{side} rfl) :=
  evidence_of .{name} (Or.{side} rfl) (by lem_rfl)
""")


def replay(work, jobs):
    subprocess.run(["lake", "build", "--wfail", "+Silmaril.Logic.Lem.Shallow.Focused",
                    "+Silmaril.Logic.Lem.Shallow.Replay", "+Silmaril.Logic.Lem.Shallow.MaybeClaims"],
                   cwd=ROOT, check=True)
    env = dict(os.environ, LEAN_PATH=str(work))

    def compile_module(name):
        print("Checking", name, flush=True)
        start = time.monotonic()
        p = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                            "-R", work, "-o", work / (name + ".olean"), work / (name + ".lean")],
                           cwd=ROOT, env=env, stdout=subprocess.PIPE, text=True)
        print(p.stdout, end="", flush=True)
        p.check_returncode()
        print(f"Checked {name} in {time.monotonic() - start:.1f}s", flush=True)

    compile_module("AST")
    compile_module("Whole")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(compile_module, ["Inputbasic_classes", "Hol", "Isabelle", "Inputbool", "Inputfunction", "Inputmaybe"]))
    compile_module("Original")


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--library", type=Path, help="read the four checked files locally instead of fetching the pin")
    args.add_argument("--out", type=Path, help="preserve the generated Lean modules in a new directory")
    args.add_argument("--jobs", type=int, default=1, help="maximum simultaneous kernel checks")
    opts = args.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = opts.out.resolve() if opts.out else Path(tmp) / "proof"
        work.mkdir()
        generate(work, opts.library or fetch(Path(tmp), URL) / "library")
        replay(work, opts.jobs)


if __name__ == "__main__":
    main()
