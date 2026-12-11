"""Replay all saved primitive equations on both original Pervasives_extra imports.

Run from the repository with PYTHONPATH=tests/lem python3 -B -m library.primitive_imports.
An optional argument supplies a local clone of the pinned Lem compiler repository.
"""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import tempfile

from check import HERE, REV, URL, checkout, run
from checkpoint import ast_hashes, compiled_standard
from coverage import TARGETS, driver_environment, reference


def replay(work, remote):
    revision = run("git", "rev-parse", "HEAD", text=True).strip()
    dirty = bool(run("git", "status", "--porcelain"))
    src = checkout(work, remote)
    run("make", "bin/lem", cwd=src)
    # Derive the batch from the pinned typechecker, independently of Lean's import traversal.
    root = "library/pervasives_extra.lem"
    files = {p.stem.capitalize(): p.relative_to(src).as_posix() for p in (src / "library").glob("*.lem")}
    refs = {t: reference(src, root, t)[0] for t in TARGETS}
    if any(r["phase"] != "checked" for r in refs.values()) or refs["hol"]["modules"] != refs["isabelle"]["modules"]:
        raise SystemExit("unexpected compiler decisions for Pervasives_extra")
    paths = [files[m] for m in refs["hol"]["modules"]]
    if len(paths) != 28 or len(set(paths)) != 28 or root not in paths:
        raise SystemExit("incomplete original import closure")
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Surface.Tests",
        "+Silmaril.Logic.Lem.Library.Standard.Tests", "+Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Ordered")
    ast = ast_hashes(src, paths)
    if any(tree is None for tree in ast.values()):
        raise SystemExit("missing original syntax tree")
    env = driver_environment(work, coverage=True)
    data = json.loads(run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                          *compiled_standard(work), "--run", HERE / "library/PrimitiveImports.lean",
                          src, *paths, env=env))
    for t in TARGETS:
        keys = [tuple(k) for k in data[t]["verified"]]
        if (sorted(data[t]["files"]) != sorted(paths) or len(set(keys)) != 44
                or Counter(m for m, _ in keys) != {"Bool": 6, "Num": 34, "String": 3, "Assert_extra": 1}):
            raise SystemExit(f"incomplete primitive imports on {t}")
    if revision != run("git", "rev-parse", "HEAD", text=True).strip():
        raise SystemExit("Silmaril revision changed during replay")
    return dict(silmaril=revision, dirty=dirty or bool(run("git", "status", "--porcelain")),
                lem=REV, references=refs, targets=data, ast=ast,
                sha256={p: sha256((src / p).read_bytes()).hexdigest() for p in paths})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        result = replay(Path(directory), str(args.repository.resolve()) if args.repository else URL)
    print(json.dumps(result, sort_keys=True, indent=2))
