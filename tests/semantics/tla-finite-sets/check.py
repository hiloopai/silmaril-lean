#!/usr/bin/env python3
"""Check the FiniteSets source denotations and optionally the pinned Java tools."""

import argparse
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
REVISION = "bc1b506bdcad80bb518bf3776a9161c34ff0fc4c"
STANDARD = {
    "Naturals": "73f2a68412039aa86f37ad08f0d0fef50fa8327d0ad8806f515548c75e9d9d84",
    "Sequences": "f613cffe14133769f0972b6f6e0139aaf0773004a51bac88ada382426e3eb7f4",
    "FiniteSets": "d94cb545256539bf782fc1914842dfe8c19c1d3d4e48b8327dd0c47b74922e1e",
}


def check_reference(staging, work):
    classes = staging["build_sany"](work)
    for name in (*STANDARD, "FiniteSetsSource"):
        result = subprocess.run(
            ["java", "-cp", classes, "tla2sany.SANY", "-error-codes", f"{name}.tla"],
            cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30,
        )
        if result.returncode != 0 or f"Semantic processing of module {name}" not in result.stdout:
            raise RuntimeError(f"Unexpected SANY result for {name}:\n{result.stdout}")
    print("Pinned SANY accepted all three standards and FiniteSetsSource", flush=True)
    upstream = Path(classes).parent
    # Ant's distribution includes an optional test class tree.
    (upstream / "test-class").mkdir(exist_ok=True)
    jar = work / "tla2tools.jar"
    subprocess.run(["ant", "-q", "-f", "customBuild.xml", f"-Ddist.file={jar}", "dist"],
                   cwd=upstream, check=True)
    (work / "FiniteSetsSource.cfg").write_text(
        "INIT Init\nNEXT Next\nINVARIANTS Duplicate Empty Finite Infinite\n", encoding="utf-8")
    result = subprocess.run(
        ["java", "-cp", str(jar), "tlc2.TLC", "-workers", "1", "FiniteSetsSource"],
        cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60,
    )
    if result.returncode != 0 or "Model checking completed. No error has been found." not in result.stdout:
        raise RuntimeError(f"Unexpected TLC result:\n{result.stdout}")
    print("Pinned TLC checked Duplicate, Empty, Finite and Infinite", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", action="store_true", help="also run pinned SANY and TLC")
    args = parser.parse_args()
    lake = os.environ.get("LAKE", "lake")
    staging = runpy.run_path(str(HERE.parent / "tla-parser" / "check.py"))
    if staging["REVISION"] != REVISION:
        raise RuntimeError("review the FiniteSets gate for the new reference revision")
    subprocess.run(
        [lake, "build", "--wfail",
         "+Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs",
         "+Silmaril.Logic.Temporal.TLA.DataElab.FiniteSets.Defs"], cwd=ROOT, check=True,
    )
    with tempfile.TemporaryDirectory(prefix="silmaril-tla-finite-sets-") as directory:
        work = Path(directory)
        for name, digest in STANDARD.items():
            source = f"src/tla2sany/StandardModules/{name}.tla"
            staging["download"](f"{staging['RAW']}/{source}", work / f"{name}.tla", digest)
        subprocess.run(
            [lake, "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
             str(HERE / "FiniteSets.lean")], cwd=ROOT,
            env={**os.environ, "SILMARIL_TLA_FINITE_SETS_FIXTURES": directory,
                 "SILMARIL_TLA_FINITE_SETS_REVISION": REVISION},
            check=True,
        )
        if args.reference:
            shutil.copyfile(HERE / "FiniteSetsSource.tla", work / "FiniteSetsSource.tla")
            check_reference(staging, work)


if __name__ == "__main__":
    main()
