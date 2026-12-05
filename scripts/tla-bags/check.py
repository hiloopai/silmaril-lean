#!/usr/bin/env python3
"""Check the Bags source denotations and optionally the pinned Java tools."""

import argparse
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FIXTURES = ROOT / "Silmaril/Logic/Temporal/TLA/DataElab/Bags/Fixtures"
REVISION = "bc1b506bdcad80bb518bf3776a9161c34ff0fc4c"
STANDARD = {
    "Naturals": "73f2a68412039aa86f37ad08f0d0fef50fa8327d0ad8806f515548c75e9d9d84",
    "Bags": "a2b668a8cf375b9ef9f2c14fdba742137ab8722ade0f41f11965c67acba76c39",
}
# Definitions that hold in the reference interpretation. The remaining
# fixture definitions exercise Lean policies outside the operators' domains.
INVARIANTS = ("TwiceTwo", "OnceOne", "Total", "Absent", "Member", "NonMember",
              "EmptyCount", "EmptyCopies")


def tlc(jar, work, module, invariants):
    (work / f"{module}.cfg").write_text(
        "INIT Init\nNEXT Next\nINVARIANTS " + " ".join(invariants) + "\n", encoding="utf-8")
    return subprocess.run(
        ["java", "-cp", str(jar), "tlc2.TLC", "-workers", "1", module],
        cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60,
    )


def check_reference(staging, work):
    classes = staging["build_sany"](work)
    for name in (*STANDARD, "BagsSource"):
        result = subprocess.run(
            ["java", "-cp", classes, "tla2sany.SANY", "-error-codes", f"{name}.tla"],
            cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30,
        )
        if result.returncode != 0 or f"Semantic processing of module {name}" not in result.stdout:
            raise RuntimeError(f"Unexpected SANY result for {name}:\n{result.stdout}")
    print("Pinned SANY accepted both standards and BagsSource", flush=True)
    upstream = Path(classes).parent
    # Ant's distribution includes an optional test class tree.
    (upstream / "test-class").mkdir(exist_ok=True)
    jar = work / "tla2tools.jar"
    subprocess.run(["ant", "-q", "-f", "customBuild.xml", f"-Ddist.file={jar}", "dist"],
                   cwd=upstream, check=True)
    result = tlc(jar, work, "BagsSource", INVARIANTS)
    if result.returncode == 0 and "Model checking completed. No error has been found." in result.stdout:
        print("Pinned TLC checked " + ", ".join(INVARIANTS), flush=True)
    else:
        raise RuntimeError(f"Unexpected TLC result:\n{result.stdout}")
    # TLC's Java override rejects a zero multiplicity. The Lean source path
    # uses the fixed BagPolicy there instead.
    (work / "BagsZero.tla").write_text(
        "---- MODULE BagsZero ----\nEXTENDS BagsSource\n"
        "Zero == ZeroCardinality = 0\n====\n", encoding="utf-8")
    result = tlc(jar, work, "BagsZero", ("Zero",))
    if result.returncode == 0 or "BagCardinality" not in result.stdout or "a bag" not in result.stdout:
        raise RuntimeError(f"TLC accepted a zero multiplicity:\n{result.stdout}")
    print("Pinned TLC rejected BagCardinality of a zero multiplicity", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", action="store_true", help="also run pinned SANY and TLC")
    parser.add_argument("--no-build", action="store_true", help="skip the Lake build of the test module")
    args = parser.parse_args()
    lake = os.environ.get("LAKE", "lake")
    staging = runpy.run_path(str(ROOT / "tests/semantics/tla-parser/check.py"))
    if staging["REVISION"] != REVISION:
        raise RuntimeError("review the Bags gate for the new reference revision")
    for name, digest in STANDARD.items():
        staging["verify"](FIXTURES / "standard" / f"{name}.tla", digest)
    if not args.no_build:
        subprocess.run(
            [lake, "build", "--wfail", "+Silmaril.Logic.Temporal.TLA.DataElab.Bags.Tests"],
            cwd=ROOT, check=True,
        )
    if args.reference:
        with tempfile.TemporaryDirectory(prefix="silmaril-tla-bags-") as directory:
            work = Path(directory)
            for name in STANDARD:
                shutil.copyfile(FIXTURES / "standard" / f"{name}.tla", work / f"{name}.tla")
            shutil.copyfile(FIXTURES / "BagsSource.tla", work / "BagsSource.tla")
            check_reference(staging, work)


if __name__ == "__main__":
    main()
