#!/usr/bin/env python3
"""Replay the pinned Transform, its one-name repair and two refactored clients."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from check import HERE, REV, ROOT, URL, fetch, run
from coverage import compiled_libraries, driver_environment


def replace_once(raw, before, after):
    if raw.count(before) != 1:
        raise ValueError(f"expected exactly one occurrence of {before!r}")
    return raw.replace(before, after)


def upstream(pin, work):
    run("make", "lem", cwd=pin)
    output = work / "out"
    output.mkdir()

    def lem(cwd, flag, file, failure=None):
        r = subprocess.run([pin / "lem", "-wl", "ign", flag, file], cwd=cwd,
                           env=dict(os.environ, LEMLIB=str(pin / "library")),
                           capture_output=True, text=True, timeout=120)
        if failure is None:
            if r.returncode:
                raise ValueError(f"{file} {flag}: {r.stderr}")
        elif r.returncode != 1 or not all(x in r.stderr for x in failure):
            raise ValueError(f"unexpected {file} {flag} result: {r.returncode}, {r.stderr}")

    original = (pin / "library/transform.lem").read_bytes()
    corrected = replace_once(original, b"find_non_pure", b"findNonPure")
    (work / "transform.lem").write_bytes(corrected)
    for flag in ("-hol", "-isa", "-lem"):
        lem(pin, flag, "library/transform.lem", ("line 213", "unbound variable: find_non_pure"))
        lem(work, flag, "transform.lem")

    # Inspect both raw outputs and re-check under the intended filenames.
    for name in ("migration_client", "collections_client"):
        file = name + ".lem"
        shutil.copy(HERE / "library/strings" / file, work / file)
        lem(work, "-lem", file)
        raw = (work / (name + "-processed.lem")).read_bytes()
        expected = b"foldr f acc xs" if name == "migration_client" else b"Map.any p m"
        if not raw.startswith(b"open import Pervasives_extra\n") or expected not in raw:
            raise ValueError(f"missing transformation in {name}")

        def signatures(text):
            return [x for x in text.splitlines() if x.startswith(b"val ")]

        if signatures(raw) != signatures((work / file).read_bytes()):
            raise ValueError(f"changed client signatures in {name}")
        (output / file).write_bytes(raw)
        if name == "migration_client":
            lem(output, "-i", file, ("line 11", "Syntax error"))
            candidate = replace_once(raw, b"(List.++)", b"List.(++)")
            (output / file).write_bytes(candidate)
        lem(output, "-i", file)
    print(f"Lem {REV} refuses Transform:213 and migration_client-processed:11. "
          "Both single-site repairs and the unedited collection client check.", flush=True)


def replay(pin, work, mode):
    lib = pin / "library"
    imports = ["pervasives_extra.lem"] + sorted(p.name for p in lib.glob("*.lem")
        if p.stem not in ("transform", "pervasives_extra", "debug"))
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Directives.Refactoring.Imports.Tests",
        "+Silmaril.Logic.Lem.Directives.Refactoring.Meaning",
        "+Silmaril.Logic.Lem.Library.Collections.Ordered.Defs",
        "+Silmaril.Logic.Lem.Library.Word.Configuration.Thms",
        "+Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter")
    env = driver_environment(work)
    lean = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true"]
    words = Path("tests/lem/library/words/Logical.lean")
    out = work / words.with_suffix(".olean")
    out.parent.mkdir(parents=True)
    run(*lean, "-o", out, words, env=env)
    libs = compiled_libraries()

    def selected(t):
        cmd = [*lean, *libs, "--run", HERE / "directives/Transform.lean", mode, lib, work, t, *imports]
        return subprocess.run(cmd, env=env, cwd=ROOT).returncode

    with ThreadPoolExecutor(2) as pool:
        if any(list(pool.map(selected, ["hol", "isa"]))):
            raise SystemExit("Transform replay failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", help="local upstream Git repository")
    parser.add_argument("--focused", action="store_true", help="select only the dependency declarations needed by the root")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        pin = fetch(work, str(Path(args.repo).resolve()) if args.repo else URL)
        upstream(pin, work)
        replay(pin, work, "focused" if args.focused else "full")


if __name__ == "__main__":
    main()
