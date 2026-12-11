"""Require Whole trees with a primitive-input law for every pinned library let rec on both selections."""

import argparse
import json
from pathlib import Path
import re
import tempfile

from check import HERE, REV, URL, fetch, run
from checkpoint import compiled_standard
from coverage import driver_environment


def replay(work, remote):
    src = fetch(work, remote)
    # Transform's unbound alias is rejected by the pinned typechecker.
    files = sorted(p for p in (src / "library").glob("*.lem") if p.name != "transform.lem")
    # All recursive definitions at this pin are top-level singletons.
    # Compare complete groups independently of Lean's parser and layout.
    expected = sorted([[p.stem.capitalize(), name.strip("()")]]
                      for p in files for name in re.findall(r"^let rec (\S+)", p.read_text(), re.M))
    if len(files) != 29 or len(expected) != 52:
        raise ValueError("unexpected pinned library inventory")
    paths = [p.relative_to(src).as_posix() for p in files]
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Tests",
        "+Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Tests",
        "+Silmaril.Logic.Lem.Reconstruction.Whole.Standard")
    env = driver_environment(work, coverage=True)
    rows = run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
               *compiled_standard(work), "--run", HERE / "recursion/Written.lean", src, *paths, env=env)
    results = dict(zip(("hol", "isabelle"), map(json.loads, rows.splitlines()), strict=True))
    for t, groups in results.items():
        if sorted(groups) != expected:
            raise ValueError(f"{t} does not cover the original recursive declarations: {groups}")
    return dict(lem=REV, files=paths, jobs=results)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        result = replay(Path(directory), str(args.repository.resolve()) if args.repository else URL)
    print(json.dumps(result, indent=2))
