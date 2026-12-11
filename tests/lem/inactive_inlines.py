#!/usr/bin/env python3
"""Check excluded inline bodies against pinned Lem and both linked selections."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from check import HERE, REV, URL, fetch, run
from coverage import compiled_libraries, driver_environment

BASE = "val f : bool -> bool\nlet f x = x\nlet inline {ocaml} f x = "
CLASSES = "class (Tag 'a) val tag : 'a -> bool end\nclass (Req 'a) val req : 'a -> bool end\n"
INSTANCE = "instance (Req bool) let req x = x end\n"
USE = "val test : forall 'a. Tag 'a => 'a -> bool\nlet test x = tag x\nlet inline {ocaml} test x = req true\n"
CASES = {
    "different": (BASE + "false", True),
    "missing": (BASE + "missing", False),
    "later": (BASE + "missing\nlet missing = true", False),
    "type": (BASE + "fun y -> y", False),
    "token": (BASE + "`I` x", False),
    "capture": ("val f : bool -> bool -> bool\nlet f x y = y\nlet inline {ocaml} f x = fun y -> x", True),
    "alias": ("val f [`keep`] : bool -> bool\nlet f x = x\nlet inline {coq} keep x = x", True),
    "early_instance": (CLASSES + INSTANCE + USE, True),
    "late_instance": (CLASSES + USE + INSTANCE, False),
    "no_instance": (CLASSES + USE, False),
}
FILES = ["bool.lem", "basic_classes.lem", "function.lem", "tuple.lem", "maybe.lem"]
SHARED = [("Bool.-->", 93, 0), ("Basic_classes.pairEqual", 321, 2), ("Function.id", 18, 0)]
HOL = [SHARED[0], ("Basic_classes.minByLessEqual", 232, 0), ("Basic_classes.maxByLessEqual", 236, 0),
       *SHARED[1:], ("Function.flip", 68, 0), ("Tuple.swap", 83, 0)]


def replay(src, work, compiled):
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Directives.Inactive.Tests")
    libs = compiled_libraries() if compiled else []
    env = driver_environment(work)
    tool = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", *libs, "--run",
            HERE / "directives/Inactive.lean"]

    def reference(directory, flag, names, good):
        r = subprocess.run([src / "bin/lem", flag, "-wl", "ign", "-auxiliary_level", "auto", "-outdir", work, *names],
                           cwd=directory, env=dict(os.environ, LEMLIB=str(src / "library")),
                           capture_output=True, text=True, timeout=120)
        if (good and r.returncode != 0) or (not good and (r.returncode != 1 or "Type error" not in r.stderr)):
            raise SystemExit(f"unexpected Lem result for {names} {flag}: {r.stderr}")

    expected = {}
    for name, (text, good) in CASES.items():
        file = f"probe_{name}.lem"
        (work / file).write_text(text + "\n", encoding="utf-8")
        expected[file] = str(good).lower()
        for flag in ["-hol", "-isa"]:
            reference(work, flag, [file], good)
    rows = run(*tool, work, *expected, text=True, env=env).splitlines()
    if rows != list(expected.values()):
        raise SystemExit(f"unexpected probe results: {rows}")
    print(f"Lem {REV}, both single checks and the strict pair agree on {len(rows)} probes.")

    for flag in ["-hol", "-isa"]:
        reference(src / "library", flag, FILES, True)
    rows = run(*tool, src / "library", *FILES, text=True, env=env).splitlines()
    wanted = [f"{target}\t{key}\t{line}\t{needs}" for target, sites in [("hol", HOL), ("isabelle", SHARED)]
              for key, line, needs in sites]
    if rows != wanted:
        raise SystemExit(f"unexpected excluded sites: {rows}")
    print("\n".join(rows))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path, help="optional local Lem repository")
    parser.add_argument("--compiled", action="store_true", help="load the common linker's native libraries")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, str(args.repository.resolve()) if args.repository else URL)
        run("make", "bin/lem", cwd=src)
        replay(src, work, args.compiled)
