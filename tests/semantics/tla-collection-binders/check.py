#!/usr/bin/env python3
"""Check collection denotations and optionally compare set algebra with pinned SANY."""

import argparse
import os
from pathlib import Path
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
REVISION = "bc1b506bdcad80bb518bf3776a9161c34ff0fc4c"
SOURCE = "test-model/examples/SpecifyingSystems/CachingMemory/WriteThroughCache.tla"


def check_sany(staging, work):
    classes = staging["build_sany"](work)
    syntax = HERE.parent / "tla-parser" / "SanySyntax.java"
    levels = HERE.parent / "tla-named-functions" / "SanyLevels.java"
    subprocess.run(["javac", "-cp", classes, "-d", str(work), str(syntax), str(levels)], check=True)
    java = ["java", "-cp", os.pathsep.join([str(work), classes])]
    constants = ("Intersection Difference Included Power Flatten FlattenPower Flat Nested "
                 "EmptyInter EmptyDiff EmptyIncluded EmptyExcluded EmptyPower EmptyUnion EmptyProduct")
    cases = {
        "SetAlgebra.tla": [(name, "0") for name in constants.split()] + [("StateInter", "1"), ("Step", "2")],
        "SetAlgebraUnicode.tla": [("Intersection", "0"), ("Included", "0"), ("Flat", "0")],
    }
    subprocess.run(
        [*java, "SanySyntax", *(arg for name in cases for arg in (name, "accept"))], cwd=HERE, check=True
    )
    for name, operators in cases.items():
        subprocess.run(
            [*java, "SanyLevels", name, *(arg for pair in operators for arg in pair)], cwd=HERE, check=True
        )
    print("Pinned JavaCC syntax and SANY operator levels passed for both set-algebra modules", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sany", action="store_true", help="also run the pinned reference frontends")
    args = parser.parse_args()
    lake = os.environ.get("LAKE", "lake")
    staging = runpy.run_path(str(HERE.parent / "tla-parser" / "check.py"))
    if staging["REVISION"] != REVISION:
        raise RuntimeError("review the collection fixtures after the parser fixture revision change")
    subprocess.run(
        [lake, "build", "--wfail", "+Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs",
         "+Silmaril.Logic.Temporal.TLA.DataElab.Instances.Defs",
         "+Silmaril.Logic.Temporal.TLA.DataElab.Collections.Examples"],
        cwd=ROOT,
        check=True,
    )
    lean = [lake, "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true"]
    subprocess.run([*lean, str(HERE / "SetAlgebra.lean")], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(prefix="silmaril-tla-collections-") as directory:
        work = Path(directory)
        path = work / "WriteThroughCache.tla"
        staging["download"](f"{staging['RAW']}/{SOURCE}", path, staging["UPSTREAM"][SOURCE])
        subprocess.run(
            [*lean, "--run", str(HERE / "WriteThroughCache.lean"), str(path)],
            cwd=ROOT,
            check=True,
        )
        if args.sany:
            check_sany(staging, work)


if __name__ == "__main__":
    main()
