#!/usr/bin/env python3
"""Compare the original OCaml Light domain relations and their generated constructors."""
import argparse
import os
from pathlib import Path
import re
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import HERE, URL, fetch, run
from checkpoint import compiled_standard
from coverage import driver_environment, reference


def replay(work, remote):
    src = fetch(work, remote)
    root = "examples/ocaml_light/caml_typedef.lem"
    lines = (src / root).read_bytes().splitlines(keepends=True)
    focus = work / "caml_typedef.lem"
    focus.write_bytes(b"".join(lines[:304] + lines[1475:1550]))
    env = dict(os.environ, LEMLIB=str(src / "library"))
    run("make", "bin/lem", cwd=src)
    lem = src / "bin/lem"
    expected = []
    names = None
    for flag, target in [("-hol", "hol"), ("-isa", "isabelle")]:
        tables = []
        for path in [src / root, focus]:
            checked, _ = reference(src, str(path), target)
            modules = checked.get("modules", [])
            if not checked.get("emitted") or len(set(modules)) != 18 or "Caml_typedef" not in modules:
                raise ValueError(f"incomplete pinned {target} environment")
            if names is not None and modules != names:
                raise ValueError("different import closures")
            names = modules
            printed = run(lem, flag, "-print_env", "-wl", "ign", "-outdir", work, path, cwd=work, env=env, text=True)
            rows = re.findall(r"^  val (JdomE\w+_witness : [^\n]*(?:\n {4,}[^\n]*)*)", printed, re.M)
            tables.append(sorted(flag + " " + " ".join(r.split()) for r in rows))
        if len(set(tables[0])) != 11 or tables[0] != tables[1]:
            raise ValueError("different or incomplete constructor tables")
        expected.extend(tables[0])

    run("make", "-C", "library", "ocaml-libs", cwd=src, env=env)
    run("make", "-C", "ocaml-lib", "extract_zarith", cwd=src)
    lib = src / "ocaml-lib/_build_zarith"
    run(lem, "-ocaml", "-wl", "ign", focus.name, cwd=work, env=env)
    (work / "domain.ml").write_bytes((HERE / "indreln/domain.ml").read_bytes())
    run("ocamlfind", "ocamlopt", "-package", "zarith", "-linkpkg", "-I", lib, "-I", lib / "num_impl_zarith",
        lib / "extract.cmxa", "caml_typedef.ml", "domain.ml", "-o", "domain", cwd=work)
    run(work / "domain", cwd=work)
    print("Pinned OCaml accepted the nested binding and rejected both mismatched children.", flush=True)

    inputs = [src / root, *(src / "library" / (m.lower() + ".lem") for m in names if m != "Caml_typedef")]
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Indreln.Source.Chain.Tests")
    env = driver_environment(work)
    out = run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", *compiled_standard(work),
              "--run", HERE / "indreln/Chain.lean", *inputs, text=True, env=env)
    if sorted(out.splitlines()) != sorted(expected):
        raise ValueError("installed constructors differ from the pinned environments")
    print("Both selections linked the focused groups with all 17 imports and matched all 11 constructor schemes.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--remote", default=URL, help="repository containing the Lem pin")
    with tempfile.TemporaryDirectory() as tmp:
        replay(Path(tmp), parser.parse_args().remote)
