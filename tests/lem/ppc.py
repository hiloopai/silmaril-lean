#!/usr/bin/env python3
"""Check the PPC kernel fixture and compare its clients with the pinned Lem compiler."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from check import URL, fetch, run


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


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 -B tests/lem/ppc.py [LEM_GIT_REPOSITORY]")
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), str(Path(sys.argv[1]).resolve()) if len(sys.argv) == 2 else URL)
