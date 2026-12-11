"""Replay the pinned classes2.lem import closure and compare six observations with OCaml.

From the repository root run PYTHONPATH=tests/lem python3 -B -m recursion.classes2.
The optional argument is a local Lem git repository containing the pinned commit.
"""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import tempfile

from check import HERE, REV, URL, checkout, run
from checkpoint import ast_hashes, compiled_standard
from coverage import TARGETS, driver_environment, reference

ROOT = "tests/backends/classes2.lem"
NUM = [(33, 35), (52, 54), (233, 241), (292, 300)]


def compare(work, src, data):
    reduced = dict(data.pop("reduced"))
    lines = (src / "library/num.lem").read_bytes().splitlines(keepends=True)
    selected = b"".join(line for lo, hi in NUM for line in lines[lo - 1:hi])
    if reduced["classes2.lem"].encode() != (src / ROOT).read_bytes() or reduced["num.lem"].encode() != selected:
        raise ValueError("kernel fixture differs from the pinned root or Num slices")
    (work / "client.lem").write_bytes(data.pop("client").encode())
    env = dict(os.environ, LEMLIB=str(src / "library"))
    run(src / "bin/lem", "-wl", "ign", "-auxiliary_level", "all", "-isa", "-hol", "-ocaml",
        "-outdir", work, ROOT, work / "client.lem", cwd=src, env=env)
    if ("cheat (* the termination proof *)" not in (work / "classes2AuxiliaryScript.sml").read_text()
            or "termination to_num_bintree by lexicographic_order" not in (work / "Classes2Auxiliary.thy").read_text()):
        raise ValueError("unexpected termination scripts")
    run("make", "ocaml-libs", cwd=src / "library", env=env)
    run("make", "extract_zarith", cwd=src / "ocaml-lib")
    lib = src / "ocaml-lib/_build_zarith"
    (work / "main.ml").write_text('let () = List.iter (Printf.printf "%d\\n") '
                                  'Client.[direct_b; direct_n; via_b; via_n; pair_a; pair_b]\n')
    run("ocamlfind", "ocamlopt", "-package", "zarith", "-linkpkg", "-I", lib, "-I", lib / "num_impl_zarith",
        lib / "extract.cmxa", "classes2.ml", "client.ml", "main.ml", "-o", "observe", cwd=work)
    return list(map(int, run(work / "observe", cwd=work).splitlines()))


def replay(work, remote):
    revision = run("git", "rev-parse", "HEAD", text=True).strip()
    dirty = bool(run("git", "status", "--porcelain"))
    src = checkout(work, remote)
    run("make", "bin/lem", cwd=src)
    files = {f.stem.capitalize(): f.relative_to(src).as_posix() for f in (src / "library").glob("*.lem")}
    files["Classes2"] = ROOT
    refs = [reference(src, ROOT, target)[0] for target in TARGETS]
    if any(r["phase"] != "checked" or not r["emitted"] or r["modules"] != refs[0]["modules"] for r in refs):
        raise ValueError("compiler selections differ or failed for Classes2")
    paths = [files[name] for name in refs[0]["modules"]]
    if len(paths) != 29 or len(set(paths)) != 29 or ROOT not in paths:
        raise ValueError("incomplete original import closure")
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Surface.Tests",
        "+Silmaril.Logic.Lem.Recursion.Nominal.Binary.Classes2.Named", "+Silmaril.Logic.Lem.Recursion.Nominal.Binary.Tests")
    ast = ast_hashes(src, paths)
    if any(tree is None for tree in ast.values()):
        raise ValueError("missing projected syntax tree")
    env = driver_environment(work, coverage=True)
    data = json.loads(run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                          *compiled_standard(work), "--run", HERE / "recursion/Classes2.lean",
                          src, *paths, env=env))
    ocaml = compare(work, src, data)
    for t in TARGETS:
        if sorted(data[t]["files"]) != sorted(paths) or data[t]["client"] != ocaml or data[t]["sumLine"] != 22:
            raise ValueError(f"incomplete or different observations for {t}")
    if revision != run("git", "rev-parse", "HEAD", text=True).strip():
        raise ValueError("Silmaril revision changed during replay")
    return dict(silmaril=revision, dirty=dirty or bool(run("git", "status", "--porcelain")), lem=REV,
                ast=ast, sha256={p: sha256((src / p).read_bytes()).hexdigest() for p in paths},
                targets=data, ocaml=ocaml)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        result = replay(Path(directory), str(args.repository.resolve()) if args.repository else URL)
    print(json.dumps(result, sort_keys=True, indent=2))
