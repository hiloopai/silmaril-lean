#!/usr/bin/env python3
"""Check the TLC `:>`/`@@` source denotations and optionally the pinned Java tools."""

import argparse
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FIXTURES = ROOT / "Silmaril/Logic/Temporal/TLA/DataElab/TLC/Fixtures"
REVISION = "bc1b506bdcad80bb518bf3776a9161c34ff0fc4c"
STANDARD = {
    "Naturals": "73f2a68412039aa86f37ad08f0d0fef50fa8327d0ad8806f515548c75e9d9d84",
    "Sequences": "f613cffe14133769f0972b6f6e0139aaf0773004a51bac88ada382426e3eb7f4",
    "FiniteSets": "d94cb545256539bf782fc1914842dfe8c19c1d3d4e48b8327dd0c47b74922e1e",
    "TLC": "86382b81fdf63d2b7d3fdfd28002b46377c63c5673dba8f9500373ee989bdecf",
}
# Definitions that hold in the reference interpretation. OutOfDomain and
# NonFunction exercise Lean policies outside the operators' domains.
INVARIANTS = ("Shared", "LeftOnly", "RightOnly", "Keys", "Flipped", "EmptyLeft", "Grouped")
# TLC raises an error where the Lean source path applies a fixed policy.
ERRORS = {
    "OutOfDomain": "which is not in the domain of the function",
    "NonFunction": "first argument of @@ should be a function",
}


def tlc(jar, work, module, invariants):
    (work / f"{module}.cfg").write_text(
        "INIT Init\nNEXT Next\nINVARIANTS " + " ".join(invariants) + "\n", encoding="utf-8")
    return subprocess.run(
        ["java", "-cp", str(jar), "tlc2.TLC", "-workers", "1", module],
        cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60,
    )


def check_reference(staging, work):
    classes = staging["build_sany"](work)
    for name in (*STANDARD, "TLCSource"):
        result = subprocess.run(
            ["java", "-cp", classes, "tla2sany.SANY", "-error-codes", f"{name}.tla"],
            cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30,
        )
        if result.returncode != 0 or f"Semantic processing of module {name}" not in result.stdout:
            raise RuntimeError(f"Unexpected SANY result for {name}:\n{result.stdout}")
    print("Pinned SANY accepted all four standards and TLCSource", flush=True)
    upstream = Path(classes).parent
    # Ant's distribution includes an optional test class tree.
    (upstream / "test-class").mkdir(exist_ok=True)
    jar = work / "tla2tools.jar"
    subprocess.run(["ant", "-q", "-f", "customBuild.xml", f"-Ddist.file={jar}", "dist"],
                   cwd=upstream, check=True)
    result = tlc(jar, work, "TLCSource", INVARIANTS)
    if result.returncode == 0 and "Model checking completed. No error has been found." in result.stdout:
        print("Pinned TLC checked " + ", ".join(INVARIANTS), flush=True)
    else:
        raise RuntimeError(f"Unexpected TLC result:\n{result.stdout}")
    for name, message in ERRORS.items():
        module = f"TLC{name}"
        (work / f"{module}.tla").write_text(
            f"---- MODULE {module} ----\nEXTENDS TLCSource\n"
            f"Probe == {name} = {name}\n====\n", encoding="utf-8")
        result = tlc(jar, work, module, ("Probe",))
        if result.returncode == 0 or message not in result.stdout:
            raise RuntimeError(f"TLC accepted {name}:\n{result.stdout}")
        print(f"Pinned TLC rejected {name} ({message})", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", action="store_true", help="also run pinned SANY and TLC")
    parser.add_argument("--no-build", action="store_true", help="skip the Lake build of the test module")
    args = parser.parse_args()
    lake = os.environ.get("LAKE", "lake")
    staging = runpy.run_path(str(ROOT / "tests/semantics/tla-parser/check.py"))
    if staging["REVISION"] != REVISION:
        raise RuntimeError("review the TLC gate for the new reference revision")
    for name, digest in STANDARD.items():
        staging["verify"](FIXTURES / "standard" / f"{name}.tla", digest)
    if not args.no_build:
        subprocess.run(
            [lake, "build", "--wfail", "+Silmaril.Logic.Temporal.TLA.DataElab.TLC.Tests"],
            cwd=ROOT, check=True,
        )
    if args.reference:
        with tempfile.TemporaryDirectory(prefix="silmaril-tla-tlc-") as directory:
            work = Path(directory)
            for name in STANDARD:
                shutil.copyfile(FIXTURES / "standard" / f"{name}.tla", work / f"{name}.tla")
            shutil.copyfile(FIXTURES / "TLCSource.tla", work / "TLCSource.tla")
            check_reference(staging, work)


if __name__ == "__main__":
    main()
