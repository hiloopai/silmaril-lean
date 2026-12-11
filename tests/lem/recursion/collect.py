#!/usr/bin/env python3
"""Replay imported OCaml Light traversals in the linked mathematical and reference models."""
import argparse
import os
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import HERE, URL, fetch, run
from checkpoint import compiled_standard
from coverage import driver_environment


def ocaml(work, src, client):
    """Run both sets of observations on the unchanged prefix, including native equality on user types."""
    env = dict(os.environ, LEMLIB=str(src / "library"))
    compiler = src / "bin/lem"
    run("make", "-C", "library", "ocaml-libs", cwd=src, env=env)
    run("make", "-C", "ocaml-lib", "extract_zarith", cwd=src)
    lib = src / "ocaml-lib/_build_zarith"
    original = (src / "examples/ocaml_light/caml_typedef.lem").read_bytes()
    (work / "caml_typedef.lem").write_bytes(b"".join(original.splitlines(keepends=True)[:1251]))
    (work / "client.lem").write_bytes(client.read_bytes())
    run(compiler, "-wl", "ign", "-ocaml", "caml_typedef.lem", "client.lem", env=env, cwd=work)
    (work / "check.ml").write_text(
        "let () = let expected = List.init 8 (fun _ -> true) in\n"
        "  if Client.inspect <> expected || Client.bound <> expected then exit 1\n")
    run("ocamlfind", "ocamlopt", "-package", "zarith", "-linkpkg", "-I", lib, "-I",
        lib / "num_impl_zarith", lib / "extract.cmxa", "caml_typedef.ml", "client.ml", "check.ml",
        "-o", "check", cwd=work)
    run(work / "check", cwd=work)
    print("Reference OCaml passed eight shared and eight equality-dependent observations.", flush=True)


def replay(work, remote, full, mutual=False, equations=False):
    src = fetch(work, remote)
    run("make", "bin/lem", cwd=src)
    name = "equations" if equations else "mutual" if mutual else "collect"
    client = HERE / "recursion" / f"{name}_client.lem"
    run(src / "bin/lem", "-wl", "ign", "-lib", src / "examples/ocaml_light", client,
        env=dict(os.environ, LEMLIB=str(src / "library")), cwd=work)
    print("Lem type-checked the client importing the complete original file.", flush=True)
    if mutual:
        ocaml(work, src, client)
    env = driver_environment(work)
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Recursion.Nominal.Collect.Linked",
        "+Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Linked",
        "+Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Read")
    cmd = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
           *compiled_standard(work), "--run", HERE / "recursion/Collect.lean", src, client]
    if equations or mutual:
        cmd.append(name)
    print(run(*cmd, text=True, env=env), end="", flush=True)
    if full:
        print(run(*cmd, "full", text=True, env=env), end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--remote", default=URL, help="repository containing the Lem pin")
    parser.add_argument("--full", action="store_true", help="also report whole-file diagnostics")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--equations", action="store_true",
                      help="check the complete prefix through line 1470 and the unsigned equations")
    mode.add_argument("--mutual", action="store_true",
                        help="check the original first 1251 lines and run OCaml (requires ocamlbuild and zarith)")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        replay(Path(temp), args.remote, args.full, args.mutual, args.equations)
