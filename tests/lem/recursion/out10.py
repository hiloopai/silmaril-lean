"""Replay every original Out10 input. Report a refutation separately from a successful link."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import tempfile

from check import HERE, REV, URL, checkout, run
from checkpoint import ast_hashes, compiled_standard
from coverage import TARGETS, driver_environment, reference

ROOT = "tests/backends/textests/out10.lem"


def replay(work, remote):
    rev = run("git", "rev-parse", "HEAD", text=True).strip()
    dirty = bool(run("git", "status", "--porcelain"))
    src = checkout(work, remote)
    run("make", "bin/lem", cwd=src)
    files = {p.stem.capitalize(): p.relative_to(src).as_posix() for p in (src / "library").glob("*.lem")}
    files["Out10"] = ROOT
    refs = {t: reference(src, ROOT, t)[0] for t in TARGETS}
    for t, r in refs.items():
        if (r["phase"] != "checked" or r["emitted"] or r["modules"] != refs["hol"]["modules"]
                or "No translation for relation reduce, mode input -> output" not in r["message"]
                or "Blocking rule is ctx_app_arg" not in r["message"]):
            raise ValueError(f"unexpected reference outcome for {t}")
    paths = [files[name] for name in refs["hol"]["modules"]]
    if len(paths) != 18 or len(set(paths)) != 18 or ROOT not in paths:
        raise ValueError("incomplete original import closure")
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Surface.Tests",
        "+Silmaril.Logic.Lem.Recursion.Examples.Out10.Targets",
        "+Silmaril.Logic.Lem.Recursion.Examples.Out10.Written.Thms", "+Silmaril.Logic.Lem.Recursion.Spine.Search.Site")
    ast = ast_hashes(src, paths)
    if any(tree is None for tree in ast.values()) or ast[ROOT]["declarations"] != 6:
        raise ValueError("missing projected syntax")
    runtime = compiled_standard(work)
    data = json.loads(run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                          *runtime, "--run", HERE / "recursion/Out10.lean", src, *paths,
                          env=driver_environment(work)))
    for t in TARGETS:
        if sorted(data[t]["files"]) != sorted(paths) or data[t]["refuted"] != "Out10.eval":
            raise ValueError(f"incomplete or different refutation for {t}")
    if rev != run("git", "rev-parse", "HEAD", text=True).strip():
        raise ValueError("Silmaril revision changed during replay")
    return dict(silmaril=rev, dirty=dirty or bool(run("git", "status", "--porcelain")), lem=REV,
                ast=ast, sha256={p: sha256((src / p).read_bytes()).hexdigest() for p in paths},
                reference=refs, refutations=data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        result = replay(Path(directory), str(args.repository.resolve()) if args.repository else URL)
    print(json.dumps(result, sort_keys=True, indent=2))
