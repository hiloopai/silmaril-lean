#!/usr/bin/env python3
"""Check the linked PPC slices and replay the original functions with the pinned compiler."""

import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

from check import HERE, URL, fetch, run


def slices(src, inputs):
    image, value = map(dict, inputs)
    lib = src / "library"
    ppc = src / "examples/ppcmem-model"

    def take(folder, name, *ranges):
        lines = (folder / name).read_bytes().splitlines(keepends=True)
        return b"".join(line for lo, hi in ranges for line in lines[lo - 1:hi]).decode()

    if image != {
        "maybe.lem": take(lib, "maybe.lem", (15, 17)),
        "pervasives_extra.lem": "include import Maybe",
        "machineDefUtils.lem": take(ppc, "machineDefUtils.lem", (1, 1), (37, 39)),
    }:
        raise ValueError("optional projection inputs differ from the selected source")
    body = take(ppc, "machineDefValue.lem", (1, 1), (33, 39), (52, 54), (68, 68), (88, 104), (170, 186))
    if value != {
        "bool.lem": take(lib, "bool.lem", (15, 19)),
        "basic_classes.lem": take(lib, "basic_classes.lem", (5, 5), (22, 25), (55, 55), (62, 63),
                                  (70, 73), (77, 78), (86, 86), (166, 166), (173, 174), (263, 265), (267, 269)),
        "maybe.lem": take(lib, "maybe.lem", (15, 17)),
        "set.lem": "open import Basic_classes\n" + take(lib, "set.lem", (113, 113)),
        "map.lem": "open import Basic_classes Maybe Set\n" + take(
            lib, "map.lem", (14, 14), (44, 46), (48, 50), (119, 119), (181, 181), (214, 215)),
        "num.lem": take(lib, "num.lem", (164, 164)),
        "pervasives_extra.lem": "include import Basic_classes Num Maybe Map",
        "machineDefUtils.lem": take(ppc, "machineDefUtils.lem", (1, 1)),
        "machineDefFreshIds.lem": take(ppc, "machineDefFreshIds.lem", (1, 1), (30, 30), (32, 32)),
        "bitwiseCompatibility.lem": take(ppc, "bitwiseCompatibility.lem", (14, 14), (16, 16)),
        "machineDefValue.lem": body,
    }:
        raise ValueError("machine operation inputs differ from the selected source")
    return body


def compare(work, src, body):
    # The native compiler sees all the original imports, including complete Utils.
    imported = ["bitwiseCompatibility", "machineDefUtils", "machineDefFreshIds"]
    ppc = src / "examples/ppcmem-model"
    (work / "machineDefValue.lem").write_bytes(body.encode())
    run(src / "lem", "-lib", ppc, "-wl", "ign", "-outdir", work, "-hol", "-isa", "-ocaml",
        *(ppc / (n + ".lem") for n in imported), "machineDefValue.lem",
        cwd=work, env=dict(os.environ, LEMLIB=str(src / "library")))

    # Printer checks only. Remove comments so inactive cases cannot satisfy them.
    for file, snippets in [
        ("machineDefUtilsScript.sml", ["case f x of SOME y => y", "SOME _ =>T | NONE => F"]),
        ("MachineDefUtils.thy", ["Finite_Set.fold", "Some _ =>True | None => False",
                                 "Set.insert (case f x of Some y => y"]),
        ("machineDefValueScript.sml", ["Rigid (Concrete i1) => Rigid (Concrete (op i1))",
                                       "(Rigid (Concrete i1),Rigid (Concrete i2)) => Rigid (Concrete (op i1 i2))",
                                       "Flexible c => if c IN FDOM soln then (case FLOOKUP soln c of SOME x => x ) else v"]),
        ("MachineDefValue.thy", ["unop op1 (Rigid (Concrete i1)) = ( Rigid (Concrete (op1 i1)))",
                                 "binop op_op op1 (Rigid (Concrete i1)) (Rigid (Concrete i2)) = "
                                 "( Rigid (Concrete (op1 i1 i2)))",
                                 r"Flexible c => if c \<in> Map.dom soln then (case soln c of Some x => x ) else v"]),
    ]:
        text = " ".join(re.sub(r"\(\*.*?\*\)", "", (work / file).read_text(), flags=re.S).split())
        for snippet in snippets:
            if snippet not in text:
                raise ValueError(f"{file} lacks {snippet}")

    shutil.copy(HERE / "partial/observations.ml", work)
    lib = src / "ocaml-lib/_build_zarith"
    run("ocamlfind", "ocamlopt", "-package", "zarith", "-linkpkg", "-I", lib,
        "-I", lib / "num_impl_zarith", lib / "extract.cmxa", *(n + ".ml" for n in imported),
        "machineDefValue.ml", "observations.ml", "-o", "observations", cwd=work)
    run(work / "observations", cwd=work)
    print("PPC slices and both printers checked. OCaml passed 1,296 images, 7 unary, 49 binary and 100 substitution cases.")


def check(work, remote):
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Pattern.Partial.PPC")
    inputs = json.loads(run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                            "--run", "tests/lem/partial/Sources.lean"))
    src = fetch(work, remote)
    body = slices(src, inputs)
    run("make", "ocaml-libs", cwd=src / "library", env=dict(os.environ, LEMLIB=str(src / "library")))
    run("make", "extract_zarith", cwd=src / "ocaml-lib")
    compare(work, src, body)


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 -B tests/lem/partial_ppc.py [LEM_GIT_REPOSITORY]")
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), str(Path(sys.argv[1]).resolve()) if len(sys.argv) == 2 else URL)
