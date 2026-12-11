#!/usr/bin/env python3
"""Check the PPC kernel fixture and compare its clients with the pinned Lem compiler."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check import HERE, URL, fetch, run
from checkpoint import BITWISE, compiled_standard
from coverage import driver_environment


def compare(work, src, results):
    ppc = src / "examples/ppcmem-model"
    inputs = dict(results["sources"])
    for name in ("bitwiseCompatibility.lem", "machineDefFreshIds.lem"):
        if inputs[name].encode() != (ppc / name).read_bytes():
            raise ValueError(f"{name} differs from the pinned source")
    for name, ranges in [
        ("machineDefUtils.lem", [(1, 1), (208, 211)]),
        ("machineDefValue.lem", [(1, 1), (33, 39), (52, 54), (56, 58)]),
    ]:
        lines = (ppc / name).read_bytes().splitlines(keepends=True)
        selected = b"".join(line for lo, hi in ranges for line in lines[lo - 1:hi])
        if inputs[name].encode() != selected:
            raise ValueError(f"{name} differs from the declared slice")

    env = dict(os.environ, LEMLIB=str(src / "library"))
    cmd = [src / "lem", "-wl", "ign", "-lib", ppc, "-auxiliary_level", "all", "-outdir", work]
    for name in ("test.lem", "alloc.lem"):
        (work / name).write_bytes(inputs[name].encode())
    # Both printers see the complete upstream imports until we supply the Value slice below.
    run(*cmd, "-isa", "test.lem", "alloc.lem", cwd=work, env=env)
    for module, claims in [("Test", results["shifts"]), ("Alloc", results["allocation"])]:
        text = (work / (module + "Auxiliary.thy")).read_text()
        printed = [[module, name] for name in re.findall(r"^lemma (\w+) :", text, re.M)]
        if printed != [key for key, _ in claims]:
            raise ValueError(f"Isabelle assertion names differ in {module}")
    for name, missing in [("test.lem", "lsl"), ("alloc.lem", "lxor")]:
        r = subprocess.run([*cmd, "-hol", name], cwd=work, env=env, capture_output=True, text=True)
        if r.returncode != 1 or f"unbound variable for targets {{hol}}: {missing}" not in r.stderr:
            raise ValueError(f"unexpected HOL4 result for {name}: {r.stderr}")

    # Only Value is reduced for the native run. Utils and the entire library are original.
    (work / "machineDefValue.lem").write_bytes(inputs["machineDefValue.lem"].encode())
    imported = ["bitwiseCompatibility", "machineDefUtils", "machineDefFreshIds"]
    run(*cmd, "-ocaml", "-hol", *(ppc / (n + ".lem") for n in imported),
        "machineDefValue.lem", "alloc.lem", cwd=work, env=env)
    claims = results["allocation"]
    text = (work / "allocAuxiliaryScript.sml").read_text()
    printed = [["Alloc", name] for name in re.findall(r'lem_assertion "(\w+)"', text)]
    if results["holAllocation"] != claims or printed != [key for key, _ in claims]:
        raise ValueError("the HOL4 allocation client differs")

    lib = src / "ocaml-lib/_build_zarith"
    run("ocamlfind", "ocamlopt", "-package", "zarith", "-linkpkg", "-I", lib,
        "-I", lib / "num_impl_zarith", lib / "extract.cmxa", *(n + ".ml" for n in imported),
        "machineDefValue.ml", "alloc.ml", "allocAuxiliary.ml", "-o", "client", cwd=work)
    r = subprocess.run([work / "client"], cwd=work, capture_output=True, text=True)
    observed = [[["Alloc", name], status == "ok"]
                for name, status in re.findall(r"^(\w+): (ok|FAILED)$", r.stdout, re.M)]
    # Lem's generated runner exits on the first failure. The last assertion is deliberately false.
    if r.returncode != 1 or observed != claims:
        raise ValueError(f"OCaml results differ: {observed}, exit {r.returncode}")
    print("Matched the two original files, two PPC slices, printer results and three allocator outcomes.")


def check(work, remote):
    run("lake", "build", "--wfail", *("+Silmaril.Logic.Lem." + m for m in [
        "Library.Word.Agreement.Joint.Defs", "Library.Word.Laws", "Reconstruction.Meaning.Thms",
        "Shallow.Batch", "Shallow.Replay",
    ]))
    results = json.loads(run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                             "--run", "tests/lem/examples/Compatibility.lean"))
    src = fetch(work, remote)
    run("make", "ocaml-libs", cwd=src / "library", env=dict(os.environ, LEMLIB=str(src / "library")))
    run("make", "extract_zarith", cwd=src / "ocaml-lib")
    compare(work, src, results)


def imported_client(work, src):
    """Use the pinned compiler's transitive inputs, with no replacement modules."""
    client = "examples/ppcmem-model/shiftClient.lem"
    (src / client).write_text(
        "open import BitwiseCompatibility\n\n"
        "let signed (k:word) (x:word) : word = x asr k\n"
        "let unsigned k x = x lsr k\n"
        "let reversed k x = k asr x\n", encoding="utf-8")
    cmd = [src / "bin/lem", "-print_env", "-wl", "ign", "-outdir", work]
    env = dict(os.environ, LEMLIB="library")
    output = run(*cmd, "-isa", client, cwd=src, env=env, text=True)
    names = re.findall(r"^module (\w+) = struct$", output, re.M)
    modules = set(names)
    ppc = {"BitwiseCompatibility", "ShiftClient"}
    if len(names) != 30 or len(modules) != 30 or not ppc <= modules:
        raise ValueError("different PPC client closure")
    theory = " ".join((work / "ShiftClient.thy").read_text().split())
    for equation in ("signed0 (k::word0) (x::word0) = ( x >>> (unat k))", "unsigned0 k x = ( x >> (unat k))",
                     "reversed k x = ( k >>> (unat x))"):
        if theory.count(equation) != 1:
            raise ValueError(f"missing Isabelle equation {equation}")
    result = subprocess.run([*cmd, "-hol", client], cwd=src, env=env, capture_output=True, text=True)
    if (result.returncode != 1 or "unbound variable for targets {hol}: asr" not in result.stderr
            or "shiftClient.lem" not in result.stderr or "line 3" not in result.stderr):
        raise ValueError(f"unexpected HOL4 result: {result.stderr}")
    return [client, BITWISE, *(f"library/{s[0].lower()}{s[1:]}.lem" for s in sorted(modules - ppc))]


def original_imports(work, remote, native):
    src = fetch(work, remote)
    run("make", "bin/lem", cwd=src)
    paths = imported_client(work, src)
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Library.Word.Compatibility.Thms")
    compiled = compiled_standard(work) if native else []
    print(run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", *compiled,
              "--run", HERE / "examples/ShiftImports.lean", src, *paths, text=True,
              env=driver_environment(work, coverage=True)), end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path)
    parser.add_argument("--imports", action="store_true", help="run the shift client with all original imports")
    parser.add_argument("--native", action="store_true", help="load the compiled Standard checker (Linux)")
    args = parser.parse_args()
    if args.native and not args.imports:
        parser.error("--native requires --imports")
    remote = str(args.repository.resolve()) if args.repository else URL
    with tempfile.TemporaryDirectory() as tmp:
        if args.imports:
            original_imports(Path(tmp), remote, args.native)
        else:
            check(Path(tmp), remote)
