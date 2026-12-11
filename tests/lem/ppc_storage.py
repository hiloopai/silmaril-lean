#!/usr/bin/env python3
"""Check PPC Storage against pinned Lem with all 33 original imports."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check import HERE, URL, fetch, run
from checkpoint import compiled_standard
from coverage import driver_environment, reference
from example_adapters import section, signatures


PPC = "examples/ppcmem-model"
ROOT = f"{PPC}/machineDefStorageSubsystem.lem"
MODULE = "MachineDefStorageSubsystem"


def producer(work, src):
    hol, _ = reference(src, ROOT, "hol")
    error = (f'File "{PPC}/machineDefValue.lem", line 117, character 56 to line 117, character 61\n'
             "  Type error: unbound variable for targets {hol}: lxor")
    if hol != {"phase": "type", "message": error}:
        raise ValueError(f"unexpected HOL4 outcome: {hol}")
    print(error, flush=True)
    text = run(src / "bin/lem", "-isa", "-print_env", "-wl", "ign", "-outdir", work, ROOT,
               cwd=src, env=dict(os.environ, LEMLIB="library"), text=True)
    names = re.findall(r"^module (\w+) = struct$", text, re.M)
    files = {p.stem[0].upper() + p.stem[1:]: p.relative_to(src).as_posix()
             for folder in ("library", PPC) for p in (src / folder).glob("*.lem")}
    imports = [files[n] for n in names if n != MODULE]
    if len(imports) != 33 or len(set(names)) != 34 or sum(n.startswith("library/") for n in imports) != 28:
        raise ValueError("unexpected Isabelle Storage closure")
    types = work / "printed.lem"
    types.write_text(signatures(ROOT, section(text, MODULE)), encoding="utf-8")
    print("Isabelle emitted the original module with 45 exported signatures.", flush=True)
    return imports, types


def inputs(src, ordinary):
    if not ordinary:
        return ROOT
    lines = (src / ROOT).read_bytes().splitlines(keepends=True)
    if not lines[516].startswith(b"indreln [ ssmachine_trans :"):
        raise ValueError("changed declaration boundary")
    path = "prefix/machineDefStorageSubsystem.lem"
    (src / path).parent.mkdir()
    (src / path).write_bytes(b"".join(lines[:516]))
    print("Prefix only. The Storage root ends at line 516. All 33 imports are intact.", flush=True)
    return path


def check(work, remote, mode):
    src = fetch(work, remote)
    run("make", "bin/lem", cwd=src)
    imports, types = producer(work, src)
    root = inputs(src, mode == "ordinary")
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Shallow.Targets")
    env = driver_environment(work, ppc=True)
    result = subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                             *compiled_standard(work), "--run", HERE / "examples/Storage.lean",
                             mode, types, src, root, *imports], cwd=HERE.parents[1], env=env)
    if result.returncode:
        raise SystemExit(result.returncode)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path, help="local Lem Git repository")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--ordinary", action="store_const", dest="mode", const="ordinary",
                       help="use only lines 1–516 of the Storage root")
    modes.add_argument("--control", action="store_const", dest="mode", const="control",
                       help="require rejection of the intact inductive rule by the direct rule checker")
    parser.set_defaults(mode="whole")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), str(args.repository.resolve()) if args.repository else URL, args.mode)
