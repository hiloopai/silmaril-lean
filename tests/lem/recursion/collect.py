#!/usr/bin/env python3
"""Check the imported OCaml Light client against the pin and recover six nominal functions."""
import argparse
import os
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import HERE, URL, fetch, run
from checkpoint import compiled_standard
from coverage import driver_environment


def replay(work, remote, full):
    src = fetch(work, remote)
    run("make", "bin/lem", cwd=src)
    client = HERE / "recursion/collect_client.lem"
    run(src / "bin/lem", "-wl", "ign", "-lib", src / "examples/ocaml_light", client,
        env=dict(os.environ, LEMLIB=str(src / "library")), cwd=work)
    print("Lem type-checked the client importing the complete original file.", flush=True)
    env = driver_environment(work)
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Recursion.Nominal.Collect.Linked",
        "+Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Linked")
    cmd = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
           *compiled_standard(work), "--run", HERE / "recursion/Collect.lean", src, client]
    print(run(*cmd, text=True, env=env), end="", flush=True)
    if full:
        print(run(*cmd, "full", text=True, env=env), end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--remote", default=URL, help="repository containing the Lem pin")
    parser.add_argument("--full", action="store_true", help="also report whole-file diagnostics")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        replay(Path(temp), args.remote, args.full)
