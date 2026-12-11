#!/usr/bin/env python3
"""Check complete pinned roots and a separate pattern slice using Standard.mathematical."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from check import HERE, REV, ROOT, URL, fetch
from collection_sites import LEAN, ROOTS
from library.basic import write_slice


def patterns(work, src):
    dest = work / "patterns"
    dest.mkdir()
    # Use the original line numbers except for the reduced import list.
    for name, ranges in {
        "bool": [(15, 19)],
        "basic_classes": [(22, 25), (55, 55), (62, 63), (70, 73), (77, 78),
                          (86, 86), (166, 166), (172, 175), (263, 265), (267, 269)],
        "num": [(33, 35), (233, 241)],
        "set": [(65, 75), (164, 171), (183, 188), (204, 204), (215, 308)],
    }.items():
        file = dest / f"{name}.lem"
        write_slice(src, f"library/{name}.lem", file, ranges)
        imports = {"basic_classes": "Bool", "set": "Bool Basic_classes Num"}
        if name in imports:
            file.write_bytes(f"open import {imports[name]}".encode() + file.read_bytes())
    return dest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", help="local upstream Git repository")
    parser.add_argument("--check", choices=(*ROOTS, "Set_extra_arb", "patterns"), nargs="+",
                        default=["Set_helpers", "patterns"])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, str(Path(args.repo).resolve()) if args.repo else URL)
        print(f"Checking Lem {REV}", flush=True)
        env = {**os.environ, "LEAN_PATH": os.pathsep.join(filter(None, [tmp, os.getenv("LEAN_PATH")]))}

        def run(*args):
            subprocess.run(args, cwd=ROOT, env=env, check=True)

        run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Library.Collections.Client.Thms",
            "+Silmaril.Logic.Lem.Library.Collections.Ordered.Defs",
            "+Silmaril.Logic.Lem.Library.Numbers.Fields.Defs")
        for name in ("tests/lem/library/numbers/Logical", "tests/lem/standard/Logical"):
            output = work / f"{name}.olean"
            output.parent.mkdir(parents=True, exist_ok=True)
            run(*LEAN, "-o", output, f"{name}.lean")
        failures = []
        for name in dict.fromkeys(args.check):
            directory = patterns(work, src) if name == "patterns" else src / "library"
            try:
                run(*LEAN, "--run", HERE / "library/CollectionRoots.lean", directory, name)
            except subprocess.CalledProcessError:
                failures.append(name)
        if failures:
            raise SystemExit("Failed collection checks: " + ", ".join(failures))


if __name__ == "__main__":
    main()
