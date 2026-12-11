#!/usr/bin/env python3
"""Replay the original PPC and Exps pattern equations with the pinned compiler."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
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
    print("PPC slices and both printers checked. OCaml passed 256 filters, 1,296 images, "
          "2,048 predecessor and closure pairs, 7 unary, 49 binary and 100 substitution cases.")


def parameters(work, src, inputs):
    """Compare both exports in the intact file and in an executable slice."""
    a, b = map(dict, inputs)
    path = src / "tests/backends/exps.lem"
    lines = path.read_bytes().splitlines(keepends=True)
    if (a["exps.lem"].encode() + b"\n" != lines[0] + lines[52] or
            b["exps.lem"].encode() + b"\n" != lines[113]):
        raise ValueError("Exps bindings differ from the selected source")
    lib = src / "ocaml-lib/_build_zarith"
    emitted = []
    for mode in ("intact", "isolated"):
        out = work / mode
        out.mkdir()
        source = path.read_bytes() if mode == "intact" else lines[0] + lines[52] + lines[113]
        (out / "exps.lem").write_bytes(source)
        run(src / "lem", "-wl", "ign", "-hol", "-isa", "-ocaml", "exps.lem",
            cwd=out, env=dict(os.environ, LEMLIB=str(src / "library")))
        for file, rhs, param in [
            ("expsScript.sml", "case SOME (( 2 : num): num) of SOME (x : num) => x",
             "((test81:'a#'b list -> 'a) (x, [])= x)"),
            ("Exps.thy", "case Some (( 2 :: nat):: nat) of Some (x :: nat) => x",
             "test81 (x, []) = ( x )"),
        ]:
            text = " ".join(re.sub(r"\(\*.*?\*\)", "", (out / file).read_text(), flags=re.S).split())
            if rhs not in text or param not in text:
                raise ValueError(f"missing Exps equation in {mode} {file}")
        code = (out / "exps.ml").read_text().splitlines()
        emitted.append([line for line in code if line.startswith(("let test67a:", "let test81 "))])
        shutil.copy(HERE / "partial/parameters.ml", out)
        run("ocamlfind", "ocamlopt", "-package", "zarith", "-linkpkg", "-I", lib,
            "-I", lib / "num_impl_zarith", lib / "extract.cmxa", "exps.ml", "parameters.ml",
            "-o", "observe", cwd=out)
        if mode == "intact":
            result = subprocess.run([out / "observe"], cwd=out, capture_output=True, text=True)
            line = next(i + 2 for i, s in enumerate(code) if s.startswith("let test40:"))
            if (result.returncode != 2 or f'File "exps.ml", line {line},' not in result.stderr
                    or "Pattern matching failed" not in result.stderr):
                raise ValueError("expected initialization failure at test40")
        else:
            run(out / "observe", cwd=out)
    if emitted[0] != emitted[1] or len(emitted[0]) != 2:
        raise ValueError("isolated OCaml definitions differ from the originals")
    print("Both printers checked. Intact OCaml stops at test40. Isolated test67a and test81 passed, including Match_failure.")


def linked(work, src, body):
    """Run the saved-body checks, without evaluating mathematical operators."""
    from checkpoint import compiled_standard
    from coverage import driver_environment, reference

    # ocaml-libs builds ./lem. The shared reference check uses ./bin/lem.
    run("make", "bin/lem", cwd=src)
    root = "examples/ppcmem-model/machineDefValue.lem"
    ref, _ = reference(src, root, "isabelle")
    names = set(ref["modules"])
    libs = sorted(p.relative_to(src).as_posix() for p in (src / "library").glob("*.lem")
                  if p.stem.capitalize() in names)
    files = ["bitwiseCompatibility", "machineDefUtils", "machineDefFreshIds", "machineDefValue"]
    if len(libs) != 28 or names != ({Path(p).stem.capitalize() for p in libs}
                                   | {n[0].upper() + n[1:] for n in files}):
        raise ValueError("unexpected pinned import closure")
    stage = work / "ppc"
    stage.mkdir()
    (stage / "library").symlink_to(src / "library", target_is_directory=True)
    for n in files:
        source = src / "examples/ppcmem-model" / (n + ".lem")
        data = source.read_bytes()
        if n == "machineDefValue":
            data = body.encode()
        (stage / (n + ".lem")).write_bytes(data)
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Pattern.Partial.Linked.Substitution.Thms",
        "+Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Source",
        "+Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Consumer")
    env = driver_environment(work, coverage=True)
    print(run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
              *compiled_standard(work), "--run", HERE / "partial/Linked.lean",
              stage, *libs, *(n + ".lem" for n in files), env=env, text=True), end="")


def check(work, remote, imports):
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Pattern.Partial.PPC",
        "+Silmaril.Logic.Lem.Pattern.Partial.Exps")

    def inputs(*args):
        return json.loads(run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                              "--run", "tests/lem/partial/Sources.lean", *args))

    src = fetch(work, remote)
    body = slices(src, inputs())
    run("make", "ocaml-libs", cwd=src / "library", env=dict(os.environ, LEMLIB=str(src / "library")))
    run("make", "extract_zarith", cwd=src / "ocaml-lib")
    compare(work, src, body)
    parameters(work, src, inputs("exps"))
    if imports:
        linked(work, src, body)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path)
    parser.add_argument("--linked", action="store_true", help="check seven saved PPC bodies with complete library imports")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), str(args.repository.resolve()) if args.repository else URL, args.linked)
