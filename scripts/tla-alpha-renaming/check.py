#!/usr/bin/env python3
"""Check the LET-under-prime alpha-renaming fixture against Lean and pinned SANY."""

import argparse
import os
from pathlib import Path
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REVISION = "bc1b506bdcad80bb518bf3776a9161c34ff0fc4c"

# The bodies of `Next` in `Silmaril/Logic/Temporal/TLA/AlphaRenaming/Examples.lean`.
# Accepted cases name the level SANY must give `Next`; rejected ones a SANY message.
CASES = [
    ("Original", "(LET y == x IN y = u)' /\\ x # u", "2", None),
    ("Fresh", "(LET w == x IN w = u)' /\\ x # u", "2", None),
    ("Capture", "(LET u == x IN u = u)' /\\ x # u", None, "Multiply-defined symbol 'u'"),
    ("Shadow", "(LET x == x IN x = u)' /\\ x # u", None, "Multiply-defined symbol 'x'"),
    ("BinderOnly", "(LET w == x IN y = u)' /\\ x # u", None, "Unknown operator: `y'"),
    ("CaptureReading", "(LET y == x IN y = y)' /\\ x # u", "2", None),
    ("CurrentReading", "(LET y == x IN y' = u) /\\ x # u", "2", None),
    ("Unprimed", "(LET y == x IN y = u) /\\ x # u", "1", None),
]


def stage(directory):
    for name, body, _, _ in CASES:
        (directory / f"LetPrime{name}.tla").write_text(
            f"---- MODULE LetPrime{name} ----\nVARIABLES x, u\nNext == {body}\n====\n",
            encoding="utf-8")


def check_sany(staging, work):
    classes = staging["build_sany"](work)
    subprocess.run(["javac", "-cp", classes, "-d", str(work),
                    str(ROOT / "tests/semantics/tla-named-functions/SanyLevels.java")], check=True)
    for name, _, level, message in CASES:
        module = f"LetPrime{name}.tla"
        if level is not None:
            subprocess.run(["java", "-cp", os.pathsep.join([str(work), classes]), "SanyLevels",
                            module, "Next", level], cwd=work, check=True, timeout=30)
            continue
        result = subprocess.run(
            ["java", "-cp", classes, "tla2sany.SANY", "-error-codes", module],
            cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30,
        )
        if result.returncode == 0 or message not in result.stdout:
            raise RuntimeError(f"Unexpected SANY result for {module}:\n{result.stdout}")
    print(f"Pinned SANY verdicts and levels passed for {len(CASES)} LetPrime modules", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sany", action="store_true", help="also run the pinned SANY semantic oracle")
    parser.add_argument("--no-build", action="store_true", help="skip the Lean build of the fixture")
    args = parser.parse_args()
    staging = runpy.run_path(str(ROOT / "tests/semantics/tla-parser/check.py"))
    if staging["REVISION"] != REVISION:
        raise RuntimeError("review the alpha-renaming fixture after the parser fixture revision changes")
    if not args.no_build:
        lake = os.environ.get("LAKE", "lake")
        subprocess.run([lake, "build", "--wfail", "Silmaril.Logic.Temporal.TLA.AlphaRenaming.Examples"],
                       cwd=ROOT, check=True)
    if args.sany:
        with tempfile.TemporaryDirectory(prefix="silmaril-tla-alpha-") as temporary:
            work = Path(temporary)
            stage(work)
            check_sany(staging, work)


if __name__ == "__main__":
    main()
