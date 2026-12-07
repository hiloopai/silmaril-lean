#!/usr/bin/env python3
"""Check the hidden-binder-through-INSTANCE fixture against Lean and pinned SANY."""

import argparse
import os
from pathlib import Path
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REVISION = "bc1b506bdcad80bb518bf3776a9161c34ff0fc4c"


# The source texts of `Silmaril/Logic/Temporal/TLA/AlphaRenaming/Hidden/Examples.lean`.
def home(binder):
    return (f"---- MODULE HiddenHome ----\nVARIABLE x\nNoDelay == \\AA {binder} : ({binder} = FALSE /\\ "
            f"[][{binder} = TRUE /\\ {binder}' = FALSE]_x) => [](x = TRUE)\n====\n")


def host(name, declaration):
    return (f"---- MODULE {name} ----\n{declaration} h\nI == INSTANCE HiddenHome WITH x <- h\n"
            "Bound == I!NoDelay\n====\n")


CAPTURED = ("---- MODULE HiddenHostCaptured ----\nVARIABLE h\n"
            "Captured == \\AA h : (h = FALSE /\\ [][h = TRUE /\\ h' = FALSE]_h) => [](h = TRUE)\n====\n")

# (directory, binder of HiddenHome, root module, definition, level or None, rejection message or None)
CASES = [
    ("original", "h", "HiddenHome", "NoDelay", "3", None),
    ("original", "h", "HiddenHostVar", "Bound", "3", None),
    ("original", "h", "HiddenHostConst", "Bound", "3", None),
    ("renamed", "k", "HiddenHome", "NoDelay", "3", None),
    ("renamed", "k", "HiddenHostVar", "Bound", "3", None),
    ("alias", "x", "HiddenHome", None, None, "Multiply-defined symbol 'x'"),
    ("original", "h", "HiddenHostCaptured", None, None, "Multiply-defined symbol 'h'"),
]


def stage(work):
    for directory, binder in {(case[0], case[1]) for case in CASES}:
        target = work / directory
        target.mkdir()
        (target / "HiddenHome.tla").write_text(home(binder), encoding="utf-8")
        for name, declaration in [("HiddenHostVar", "VARIABLE"), ("HiddenHostConst", "CONSTANT")]:
            (target / f"{name}.tla").write_text(host(name, declaration), encoding="utf-8")
        (target / "HiddenHostCaptured.tla").write_text(CAPTURED, encoding="utf-8")


def check_sany(staging, work):
    classes = staging["build_sany"](work)
    subprocess.run(["javac", "-cp", classes, "-d", str(work),
                    str(ROOT / "tests/semantics/tla-named-functions/SanyLevels.java")], check=True)
    for directory, _, module, definition, level, message in CASES:
        cwd = work / directory
        if level is not None:
            subprocess.run(["java", "-cp", os.pathsep.join([str(work), classes]), "SanyLevels",
                            f"{module}.tla", definition, level], cwd=cwd, check=True, timeout=60)
            continue
        result = subprocess.run(
            ["java", "-cp", classes, "tla2sany.SANY", "-error-codes", f"{module}.tla"],
            cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60,
        )
        if result.returncode == 0 or message not in result.stdout:
            raise RuntimeError(f"Unexpected SANY result for {directory}/{module}:\n{result.stdout}")
    print(f"Pinned SANY verdicts and levels passed for {len(CASES)} hidden-binder cases", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sany", action="store_true", help="also run the pinned SANY semantic oracle")
    parser.add_argument("--no-build", action="store_true", help="skip the Lean build of the fixture")
    args = parser.parse_args()
    staging = runpy.run_path(str(ROOT / "tests/semantics/tla-parser/check.py"))
    if staging["REVISION"] != REVISION:
        raise RuntimeError("review the hidden-binder fixture after the parser fixture revision changes")
    if not args.no_build:
        lake = os.environ.get("LAKE", "lake")
        subprocess.run([lake, "build", "--wfail", "Silmaril.Logic.Temporal.TLA.AlphaRenaming.Hidden.Examples"],
                       cwd=ROOT, check=True)
    if args.sany:
        with tempfile.TemporaryDirectory(prefix="silmaril-tla-hidden-") as temporary:
            work = Path(temporary)
            stage(work)
            check_sany(staging, work)


if __name__ == "__main__":
    main()
