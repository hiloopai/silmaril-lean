#!/usr/bin/env python3
"""Replay whole library roots with both selections of the mathematical Standard profile."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check import HERE, REV, ROOT, URL, fetch, run
from cross_target import kernel_bool

# Counts include dependencies. A schema is not a concrete assertion.
EXPECTED = {
    "assert_extra": (0, 0), "basic_classes": (31, 0), "bool": (22, 0),
    "debug": (0, 0), "function": (31, 0), "maybe": (54, 4),
    "maybe_extra": (54, 4), "tuple": (38, 3),
}


def closures(work, src):
    paths = run("git", "ls-files", "library/*.lem", cwd=src, text=True).splitlines()
    names = {Path(path).stem.capitalize(): path for path in paths}
    if len(names) != 30:
        raise SystemExit("unexpected Lem library")
    batches = []
    rejected = {}
    for path in paths:
        with tempfile.TemporaryDirectory(dir=work) as out:
            result = subprocess.run(
                [src / "bin/lem", "-hol", "-isa", "-print_env", "-wl", "ign",
                 "-auxiliary_level", "auto", "-outdir", out, path],
                cwd=src, env=dict(os.environ, LEMLIB="library"), capture_output=True, text=True,
            )
        if result.returncode:
            if path != "library/transform.lem" or "unbound variable: find_non_pure" not in result.stderr:
                raise SystemExit(f"unexpected pinned failure for {path}\n{result.stderr}")
            # This file has one import. Its dependency has already emitted.
            parent, = [b for b in batches if b[0] == "library/pervasives_extra.lem"]
            batches.append([path, *sorted(parent)])
            rejected[path] = result.stderr.strip()
            continue
        modules = re.findall(r"^module (\w+) = struct$", result.stdout, re.M)
        files = {names[m] for m in modules}
        if path not in files or len(files) != len(modules):
            raise SystemExit(f"ambiguous reference closure for {path}")
        batches.append([path, *sorted(files - {path})])
    return batches, rejected


def replay(work, src, compiled=False):
    batches, rejected = closures(work, src)
    manifest = work / "batches.json"
    manifest.write_text(json.dumps(batches), encoding="utf-8")
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.CrossTarget.Collections.Tests")
    search = os.pathsep.join(filter(None, [str(work), os.getenv("LEAN_PATH")]))
    env = dict(os.environ, LEAN_PATH=search)
    lean = ["lake", "env", "lean", "-s", "262144", "-DautoImplicit=false", "-DwarningAsError=true"]
    for name in ["library/numbers/Logical.lean", "standard/Logical.lean"]:
        source = (HERE / name).relative_to(ROOT)
        obj = work / source.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        run(*lean, "-o", obj, source, env=env)
    if compiled:
        from coverage import compiled_libraries
        lean.extend(compiled_libraries())
    rows = run(*lean, "--run", HERE / "CrossLibrary.lean", src, manifest, text=True, env=env)
    results = [json.loads(row) for row in rows.splitlines()]
    if [r["sources"] for r in results] != batches:
        raise SystemExit("missing or reordered roots")
    for r in results:
        name = Path(r["sources"][0]).stem
        if r["sources"][0] in rejected:
            r["referenceError"] = rejected[r["sources"][0]]
        if name in EXPECTED:
            if "comparisonError" in r:
                raise SystemExit(f"{name} failed joint comparison: {r['comparisonError']}")
            for t in ["hol", "isa"]:
                if (r[t].get("closed"), r[t].get("open")) != EXPECTED[name]:
                    raise SystemExit(f"changed obligations in {name} on {t}: {r[t]}")
            if not r["sameTypes"] or (name in {"function", "maybe", "maybe_extra"} and not r["functionChain"]):
                raise SystemExit(f"lost agreement for {name}")
    checked = sum("sameTypes" in r for r in results)
    print(f"Lem {REV}: both backends emitted {len(batches) - len(rejected)}/{len(batches)} roots. Joint check passed on {checked}.")
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path, help="optional local Lem repository")
    parser.add_argument("--output", type=Path, required=True, help="per-root counts and first diagnostics")
    parser.add_argument("--kernel-bool", action="store_true", help="prove the entire Bool batch on this profile")
    parser.add_argument("--compiled", action="store_true", help="load the file checker's compiled libraries for replay")
    args = parser.parse_args()
    remote = str(args.repository.resolve()) if args.repository else URL
    revision = run("git", "rev-parse", "HEAD", text=True).strip()
    dirty = bool(run("git", "status", "--porcelain"))
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, remote)
        run("make", "bin/lem", cwd=src)
        rows = replay(work, src, args.compiled)
        report = {"lem": REV, "silmaril": revision, "dirty": dirty, "roots": rows}
        args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        if args.kernel_bool:
            kernel_bool(work, src, mathematical=True)
