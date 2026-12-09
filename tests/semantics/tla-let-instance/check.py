#!/usr/bin/env python3
"""Check nullary LET INSTANCE scope in Lean and optionally against pinned SANY."""

import argparse
import os
from pathlib import Path
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
REVISION = "bc1b506bdcad80bb518bf3776a9161c34ff0fc4c"

LIBRARIES = {
    "LetLib": "CONSTANT c\nLOCAL Hidden == c\nRead == \\A x : c = x\nVal == c",
    "LetMid": "CONSTANT d\nOut == LET K == INSTANCE LetLib WITH c <- d IN K!Read",
    "LetVarLib": "CONSTANT c\nVARIABLE y\nRead == c = y",
}

# Each case: module body, Lean verdict, pinned SANY verdict. Accepted Lean
# verdicts list definition levels, which SANY must report too. A SANY string is
# an expected diagnostic, `None` is a clean acceptance and a `warning:` prefix
# is an acceptance with that warning.
CASES = [
    ("LetHost",
     "CONSTANT x\nVARIABLE v\nTest == LET I == INSTANCE LetLib WITH c <- x IN I!Read\n"
     "Nested == LET I == INSTANCE LetLib WITH c <- x\n"
     "  J == INSTANCE LetLib WITH c <- I!Val IN J!Read\n"
     "State == LET I == INSTANCE LetLib WITH c <- v IN I!Read\n"
     "H == INSTANCE LetMid WITH d <- x\nVia == H!Out\n"
     "Primed == LET I == INSTANCE LetLib WITH c <- v' IN I!Val = v",
     "Test=0,Nested=0,State=1,Via=0,Primed=2", None),
    ("LetBinders",
     "Bound == \\E x : LET I == INSTANCE LetLib WITH c <- x IN I!Read\n"
     "Implicit == \\E c : LET J == INSTANCE LetLib IN J!Read\n"
     "Under == \\E z : LET I == INSTANCE LetLib WITH c <- z IN \\A x : I!Read",
     "Bound=0,Implicit=0,Under=0", None),
    ("LetPrivate", "CONSTANT x\nP == LET I == INSTANCE LetLib WITH c <- x IN I!Hidden",
     "unknown", "Unknown operator: `I!Hidden'"),
    ("LetOutside", "CONSTANT x\nP == LET I == INSTANCE LetLib WITH c <- x IN I!Read\nQ == I!Read",
     "unknown", "Unknown operator: `I!Read'"),
    ("LetSelf", "CONSTANT x\nP == LET I == INSTANCE LetLib WITH c <- I!Val IN I!Read",
     "unknown", "Unknown operator: `I!Val'"),
    ("LetTargetLocal", "CONSTANT x\nP == LET I == INSTANCE LetLib WITH Hidden <- x IN I!Read",
     "target", "Identifier 'Hidden' is not a legal target of a substitution"),
    ("LetTargetDef", "CONSTANT x\nP == LET I == INSTANCE LetLib WITH c <- x, Read <- x IN I!Read",
     "target", "Identifier 'Read' is not a legal target of a substitution"),
    ("LetBare", "CONSTANT x\nP == LET I == INSTANCE LetLib WITH c <- x IN I",
     "incomplete", "Operator name I is incomplete"),
    ("LetHostName", "CONSTANT x, I\nP == LET I == INSTANCE LetLib WITH c <- x IN I!Read",
     "conflict", "Multiply-defined symbol 'I'"),
    ("LetLevel", "VARIABLE v\nP == LET I == INSTANCE LetVarLib WITH c <- v, y <- v IN I!Read",
     "level", "The level of the expression or operator substituted for 'c' \nmust be at most 0"),
    # Deliberate differences: SANY warns and accepts a shadowing LET instance,
    # and accepts a parameterized LET instance outside this profile.
    ("LetShadow",
     "CONSTANT x\nP == LET I == INSTANCE LetLib WITH c <- x IN "
     "LET I == INSTANCE LetLib WITH c <- TRUE IN I!Read",
     "conflict", "warning:Multiple declarations or definitions for symbol I."),
    ("LetParam", "CONSTANT x\nP == LET I(t) == INSTANCE LetLib WITH c <- t IN I(x)!Read",
     "unsupported", None),
]


def stage(directory):
    for name, body in {**LIBRARIES, **{name: body for name, body, _, _ in CASES}}.items():
        (directory / f"{name}.tla").write_text(f"---- MODULE {name} ----\n{body}\n====\n",
                                               encoding="utf-8")


def check_sany(staging, work):
    classes = staging["build_sany"](work)
    for name, expected in [*((name, None) for name in LIBRARIES),
                           *((name, sany) for name, _, _, sany in CASES)]:
        result = subprocess.run(
            ["java", "-cp", classes, "tla2sany.SANY", "-error-codes", f"{name}.tla"],
            cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30,
        )
        accepted = result.returncode == 0 and f"Semantic processing of module {name}" in result.stdout
        if expected is None:
            correct = accepted and "Warnings" not in result.stdout
        elif expected.startswith("warning:"):
            correct = accepted and expected.removeprefix("warning:") in result.stdout
        else:
            correct = result.returncode != 0 and expected in result.stdout
        if not correct:
            raise RuntimeError(f"Unexpected SANY result for {name}:\n{result.stdout}")
    levels = HERE.parent / "tla-named-functions" / "SanyLevels.java"
    subprocess.run(["javac", "-cp", classes, "-d", str(work), str(levels)], check=True)
    for name, _, verdict, _ in CASES:
        if "=" not in verdict:
            continue
        checks = [part for entry in verdict.split(",") for part in entry.split("=")]
        subprocess.run(["java", "-cp", os.pathsep.join([str(work), classes]), "SanyLevels",
                        f"{name}.tla", *checks], cwd=work, check=True, timeout=30)
    print(f"Pinned SANY verdicts and levels passed for {len(CASES)} LET INSTANCE cases", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sany", action="store_true", help="also run the pinned SANY semantic oracle")
    args = parser.parse_args()
    lake = os.environ.get("LAKE", "lake")
    staging = runpy.run_path(str(HERE.parent / "tla-parser" / "check.py"))
    if staging["REVISION"] != REVISION:
        raise RuntimeError("review the LET INSTANCE cases after the SANY revision changes")
    subprocess.run(
        [lake, "build", "--wfail", "+Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs",
         "+Silmaril.Logic.Temporal.TLA.Resolution.Instances.Examples",
         "+Silmaril.Logic.Temporal.TLA.DataElab.Instances.Examples"],
        cwd=ROOT,
        check=True,
    )
    with tempfile.TemporaryDirectory(prefix="silmaril-tla-let-instance-") as temporary:
        directory = Path(temporary)
        stage(directory)
        subprocess.run(
            [lake, "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", "--run",
             str(HERE / "LetInstance.lean"), str(directory),
             *(arg for name, _, verdict, _ in CASES for arg in (name, verdict))],
            cwd=ROOT,
            check=True,
        )
        if args.sany:
            check_sany(staging, directory)


if __name__ == "__main__":
    main()
