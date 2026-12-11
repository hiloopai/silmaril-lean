#!/usr/bin/env python3
"""Kernel-check pinned claims, mathematical links, or Num/List source inputs."""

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

TUPLE = "fe6161fbc2c10a93e14a6cc2fd88270fd491cd95a17d743cb746bbdd2df19ad3"

EXTRA = {
    "assert_extra": "8754afc0467bbafd3130e58a32ec41613f9cd5353791cc58bcacbbfd5e79e428",
    "maybe_extra": "ab87526dc5274072fb6ac98dd6eb1e2ba14e0a9fb64548c10b5abc0d1cac2cd5",
}


def quote(library, name, digest):
    data = (library / (name + ".lem")).read_bytes()
    if sha256(data).hexdigest() != digest:
        raise SystemExit(f"{name}.lem differs from rems-project/lem {REV}")
    return 'r###"' + data.decode("utf-8") + '"###'


def checkpoints(work, name, side, size, count):
    title = name.capitalize()
    ns = "Cached" + title
    selection = f".{name} (Or.{side} rfl)"
    attrs = "attribute [local irreducible] plan Standard.Prepared.rules\n"
    header = f"""module
public import Whole
public import Silmaril.Logic.Lem.Shallow.Checkpoint
import all Silmaril.Logic.Lem.Shallow.Checkpoint
open Silmaril.Logic.Lem Shallow MaybeClaims.Whole
set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000
{attrs}set_option Elab.async false
public section
namespace {ns}
noncomputable def start := Checkpoint.start {size} (plan .{name} (.{side} rfl)) AST.inputs
"""
    prev = "start"
    prefix = f"Prefix{title}"
    for i in range(1, count + 1):
        header += f"lem_checkpoint cut{i} from {prev}\n"
        prev = f"cut{i}"
    (work / f"{prefix}.lean").write_text(header + f"end {ns}\n")
    # Certify the suffix and obtain its observation in a single kernel reduction.
    (work / f"{ns}.lean").write_text(f"""module
public import {prefix}
import all {prefix}
import all Silmaril.Logic.Lem.Shallow.Checkpoint
open Silmaril.Logic.Lem Shallow MaybeClaims.Whole
set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000
{attrs}public section
namespace {ns}
theorem verified : evidence {selection} :=
  evidence_of {selection} (by
    have eq : result {selection} = Checkpoint.run {prev}.steps := {prev}.same
    rw [eq]
    lem_rfl)
noncomputable def checked := {prev}.finish (by
  rw [← {prev}.same]
  exact accepted_of_view (result {selection}) inspect verified)
end {ns}
""")
    return f"public import {ns}", attrs, f"{ns}.verified"


def tuple_input(work, library, replay_header):
    literal = quote(library, "tuple", TUPLE)
    (work / "Inputtuple.lean").write_text(f"""module
public import Silmaril.Logic.Lem.Shallow.Replay
{replay_header}lem_file cert_tuple "tuple.lem" => {literal}
""")


def generate_tuple(work):
    for name in ("TupleWhole", "TupleOriginal"):
        shutil.copyfile(HERE / f"{name}.lean", work / f"{name}.lean")
    for target, side in (("hol", "inl"), ("isabelle", "inr")):
        title = target.capitalize()
        (work / f"Tuple{title}.lean").write_text(f"""module
public import TupleWhole
import all Silmaril.Logic.Lem.Shallow.Standard
set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000
open Silmaril.Logic.Lem Shallow TupleClaims.Whole
public theorem tuple{title} : evidence .{target} (Or.{side} rfl) := by lem_rfl
""")


def shared(work, size, count):
    """Both leaves import the same typed development on each mathematical profile."""
    header = """import all Silmaril.Logic.Lem.Shallow.Checkpoint
import all Silmaril.Logic.Lem.Standard.Carriers
open Silmaril.Logic.Lem Shallow
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000
noncomputable section
"""
    for target in ("hol", "isabelle"):
        name = "Math" + target.capitalize()
        cuts = "".join(f"lem_checkpoint c{i + 1} from c{i}\n" for i in range(count))
        (work / f"{name}Cuts.lean").write_text(f"""module
public import AST
public import Silmaril.Logic.Lem.Shallow.Checkpoint
{header}
namespace {name}
@[expose] public section
def profile := Standard.mathematical .{target}
def inputs := [AST.fbool, AST.fbasic_classes]
lem_plan plan for .{target} from inputs with profile
end
public section
attribute [local irreducible] plan Standard.Prepared.rules
def c0 := Checkpoint.start {size} plan inputs
{cuts}end
end {name}
""")
        (work / f"{name}.lean").write_text(f"""module
public import {name}Cuts
import all {name}Cuts
public import Inputbool
public import Inputbasic_classes
{header}
namespace {name}
attribute [local irreducible] plan Standard.Prepared.rules
@[expose] public def files := cert_bool.append cert_basic_classes
public def common : Checkpoint.Cache plan inputs := c{count}.finish (by lem_rfl)
end {name}
""")
        for root in ("tuple", "function"):
            client = name + root.capitalize()
            (work / f"{client}.lean").write_text(f"""module
public import {name}
import all {name}
public import Input{root}
meta import Lean.Util.CollectAxioms
{header}
namespace {client}
open {name}
attribute [local irreducible] plan common Standard.Prepared.rules Standard.prepare
@[expose] public section
def sources := files.append cert_{root}
theorem allocated : Standard.prepare .{target} sources.val (profile := profile) = .ok plan := by lem_rfl
def request := Elaboration.linkAfter plan.hooks common.val cert_{root}.val
theorem accepted : request.toOption.isSome := by lem_rfl
def cache := common.append (success request accepted)
def linked := sources.cached plan cache
theorem exact_link : Standard.linkSources .{target} _ (profile := profile) = .ok linked :=
  sources.cached_ok plan cache allocated
run_elab do
  for ax in ← Lean.collectAxioms ``exact_link do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unapproved axiom {{ax}}"
end
end {client}
""")


def large_inputs(work, library):
    """Keep the exact input certificates independent of any target or plan."""
    num = quote(library, "num", "68851771fe0e3bf06d3bae64d73da1d69af1ed09753239e428246284df926b22")
    lists = quote(library, "list", "93ef11dbc89df5fb7fec9e598b743b93691179a5c5548c7d6e70fafa758fc04e")
    header = """import all Silmaril.Logic.Lem.Shallow.Replay
open Silmaril.Logic.Lem.Shallow
@[expose] public section
set_option maxRecDepth 1000000
set_option Elab.async false
set_option maxHeartbeats 16000000
"""
    (work / "NumAst.lean").write_text(f"""module
public import AST
open Silmaril.Logic.Lem Shallow
set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000
@[expose] public section
def fnum := lem_ast% "num.lem" {num}
""")
    (work / "Inputnum.lean").write_text(f"""module
public import NumAst
public import Silmaril.Logic.Lem.Shallow.Replay
{header}lem_file cert_num "num.lem" => {num} using fnum
""")
    (work / "Inputlist.lean").write_text(f"""module
public import Silmaril.Logic.Lem.Shallow.Replay
{header}lem_file cert_list "list.lem" => {lists}
""")
    shutil.copyfile(HERE / "LibraryInputs.lean", work / "LibraryInputs.lean")


def generate(work, library, cuts=None, extra=False, root="maybe"):
    ast = """module

public import Silmaril.Logic.Lem.Shallow.Notation
open Silmaril.Logic.Lem Shallow
@[expose] public section
namespace AST
set_option maxRecDepth 65536
"""
    replay_header = """import all Silmaril.Logic.Lem.Shallow.Replay
open Silmaril.Logic.Lem.Shallow
@[expose] public section
set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 2000000
"""
    for name, digest in HASHES.items():
        literal = quote(library, name, digest)
        ast += f'def f{name} := lem_ast% "{name}.lem" {literal}\n'
        (work / f"Input{name}.lean").write_text(f"""module
public import AST
{replay_header}lem_file cert_{name} "{name}.lem" => {literal} using AST.f{name}
""")
    ast += "def inputs := [fbool, fbasic_classes, ffunction, fmaybe]\nend AST\n"
    (work / "AST.lean").write_text(ast)
    if root != "maybe":
        tuple_input(work, library, replay_header)
        if root == "inputs":
            large_inputs(work, library)
            return
        if root == "shared":
            shared(work, *(cuts or (32, 4)))
            return
        generate_tuple(work)
    if root == "tuple":
        return
    for name in ("Whole", "Original"):
        shutil.copyfile(HERE / f"{name}.lean", work / f"{name}.lean")
    for name, side in (("hol", "inl"), ("isabelle", "inr")):
        title = name.capitalize()
        imports = "public import Whole"
        proof = f"evidence_of .{name} (Or.{side} rfl) (by lem_rfl)"
        attributes = ""
        if cuts is not None:
            imports, attributes, proof = checkpoints(work, name, side, *cuts)
        (work / f"{title}.lean").write_text(f"""module
{imports}
import all Silmaril.Logic.Lem.Shallow.Standard
set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000
open Silmaril.Logic.Lem Shallow MaybeClaims.Whole
{attributes}public theorem {name} : evidence .{name} (Or.{side} rfl) :=
  {proof}
""")
    if cuts is not None:
        shutil.copyfile(HERE / "CacheClient.lean", work / "CacheClient.lean")

    if extra:
        sources = "module\npublic import Silmaril.Logic.Lem.Shallow.Replay\n" + replay_header
        for name, digest in EXTRA.items():
            literal = quote(library, name, digest)
            sources += f'lem_file file_{name} "{name}.lem" => {literal}\n'
        (work / "Extra.lean").write_text(sources)
        shutil.copyfile(HERE / "ExtraClient.lean", work / "ExtraClient.lean")


def replay(work, jobs):
    staged = (work / "CacheClient.lean").is_file()
    extra = (work / "ExtraClient.lean").is_file()
    maybe = (work / "Whole.lean").is_file()
    tuples = (work / "TupleWhole.lean").is_file()
    modules = ["Focused", "Replay", "MaybeClaims" if maybe else "Manual"]
    mathematical = (work / "MathHol.lean").is_file()
    large = (work / "LibraryInputs.lean").is_file()
    if staged or extra or mathematical or large:
        modules.append("Checkpoint")
    subprocess.run(["lake", "build", "--wfail", *("+Silmaril.Logic.Lem.Shallow." + m for m in modules)],
                   cwd=ROOT, check=True)
    env = dict(os.environ, LEAN_PATH=str(work))

    def compile_module(name):
        if staged and name in {"Hol", "Isabelle"}:
            compile_module("Prefix" + name)
            compile_module("Cached" + name)
        print("Checking", name, flush=True)
        start = time.monotonic()
        p = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                            "-R", work, "-o", work / (name + ".olean"), work / (name + ".lean")],
                           cwd=ROOT, env=env, stdout=subprocess.PIPE, text=True)
        print(p.stdout, end="", flush=True)
        p.check_returncode()
        print(f"Checked {name} in {time.monotonic() - start:.1f}s", flush=True)

    compile_module("AST")
    checks = ["Inputbasic_classes", "Inputbool"]
    if large:
        compile_module("NumAst")
        checks.extend(["Inputfunction", "Inputtuple", "Inputmaybe", "Inputlist", "Inputnum"])
    if maybe:
        compile_module("Whole")
        checks.extend(["Hol", "Isabelle", "Inputfunction", "Inputmaybe"])
    if tuples:
        compile_module("Inputtuple")
        compile_module("TupleWhole")
        checks.extend(["TupleHol", "TupleIsabelle"])
    if mathematical:
        checks.extend(["Inputfunction", "Inputtuple", "MathHolCuts", "MathIsabelleCuts"])
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(compile_module, checks))
        if mathematical:
            for suffix in ("", "Tuple", "Function"):
                list(pool.map(compile_module, ["MathHol" + suffix, "MathIsabelle" + suffix]))
    if large:
        compile_module("LibraryInputs")
    if tuples:
        compile_module("TupleOriginal")
    if maybe:
        compile_module("Original")
    if staged:
        compile_module("CacheClient")
    if extra:
        compile_module("Extra")
        compile_module("ExtraClient")


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--root", choices=["maybe", "tuple", "both", "shared", "inputs"], default="maybe",
                      help="shared links Tuple and Function with one prefix per profile. "
                           "inputs checks exact parses and schedules only, through Num and List.")
    args.add_argument("--library", type=Path, help="read the checked files locally instead of fetching the pin")
    args.add_argument("--out", type=Path, help="preserve the generated Lean modules in a new directory")
    args.add_argument("--jobs", type=int, default=1, help="maximum simultaneous kernel checks")
    args.add_argument("--checkpoints", nargs=2, type=int, metavar=("SIZE", "COUNT"),
                      help="save COUNT batches of up to SIZE jobs per file (0 for whole files)")
    args.add_argument("--maybe-extra", action="store_true",
                      help="also prove the four claims on the six-file HOL closure with five 32-job checkpoints")
    opts = args.parse_args()
    if opts.root in ("tuple", "inputs") and opts.checkpoints:
        args.error("--checkpoints requires a Maybe or shared replay")
    if opts.root in ("tuple", "shared", "inputs") and opts.maybe_extra:
        args.error("--maybe-extra requires a Maybe replay")
    if opts.checkpoints and (opts.checkpoints[0] < 0 or opts.checkpoints[1] < 1):
        args.error("SIZE must be nonnegative and COUNT positive")
    with tempfile.TemporaryDirectory() as tmp:
        work = opts.out.resolve() if opts.out else Path(tmp) / "proof"
        work.mkdir()
        generate(work, opts.library or fetch(Path(tmp), URL) / "library", opts.checkpoints, opts.maybe_extra, opts.root)
        replay(work, opts.jobs)


if __name__ == "__main__":
    main()
