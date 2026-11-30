#!/usr/bin/env python3
"""Check the pinned memory sources and parsed INSTANCE substitutions."""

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
SHA256 = "d63221a21377ee59c707dcf1ec05dd73be7616674343052a2b0d794b0c0526a2"
STANDARD = {
    "Naturals": "73f2a68412039aa86f37ad08f0d0fef50fa8327d0ad8806f515548c75e9d9d84",
    "Sequences": "f613cffe14133769f0972b6f6e0139aaf0773004a51bac88ada382426e3eb7f4",
}
MEMORY = {
    "MemoryInterface": "cb496258606d5323b1a8f1f4450460a676df68ca0f945764ac80e763078d2e5a",
    "InternalMemory": "8ba1a82a0f418b6b3c6c99ad06adfe808d604670d0d8c31ce05d53ed16d2aa73",
    "Memory": "5f8e923b62c0f67535a59374a092f502676f21eda378108f3b85caca447174e0",
}
OPERATOR_DEPENDENCIES = {
    "OpParameters": "CONSTANTS F(_), Tag",
    "OpLeaf": "EXTENDS OpParameters\nVARIABLE q\nLOCAL Hidden(arg) == F(arg)\nOut == Hidden(q')",
    "OpHidden": "LOCAL Secret(arg) == arg",
    "OpConstLeaf": "EXTENDS OpParameters\nOut == F(TRUE)",
    "OpTemporalLeaf": "EXTENDS OpParameters\nOut == F([]TRUE)",
}

# Each case supplies the same file to SANY and Lean, with their expected diagnostics.
OPERATOR_CASES = [
    ("OpGood", "EXTENDS OpParameters\nVARIABLE q\nLOCAL Keep(arg) == IF arg THEN Tag ELSE FALSE\n"
     "I == INSTANCE OpLeaf WITH F <- Keep, Tag <- TRUE\nResult == I!Out", "action", None),
    ("OpImplicit", "EXTENDS OpParameters\nVARIABLE q\nI == INSTANCE OpLeaf\nResult == I!Out",
     "action", None),
    ("OpArity", "EXTENDS OpParameters\nVARIABLE q\nKeep(a,b) == IF a THEN b ELSE FALSE\n"
     "I == INSTANCE OpLeaf WITH F <- Keep", "arity", "Expected arity 1 but found operator of arity 2"),
    ("OpInvisible", "EXTENDS OpParameters, OpHidden\nVARIABLE q\n"
     "I == INSTANCE OpLeaf WITH F <- Secret", "visibility", "Unknown operator"),
    ("OpCapturedState", "EXTENDS OpParameters\nVARIABLE q\nKeep(arg) == IF arg THEN q ELSE FALSE\n"
     "I == INSTANCE OpLeaf WITH F <- Keep", "level", "must be at most 0"),
    ("OpPrime", "EXTENDS OpParameters\nKeep(arg) == arg'\n"
     "I == INSTANCE OpConstLeaf WITH F <- Keep", "profile", "non-Leibniz operator"),
    ("OpTemporalCap", "EXTENDS OpParameters\nKeep(arg) == arg = TRUE\n"
     "I == INSTANCE OpTemporalLeaf WITH F <- Keep", "profile", "must be at least 3"),
    ("OpActionCap", "EXTENDS OpParameters\nVARIABLE q\nKeep(arg) == arg = TRUE\n"
     "I == INSTANCE OpLeaf WITH F <- Keep", "profile", None),
]


def stage_operator_cases(directory):
    sources = {**OPERATOR_DEPENDENCIES, **{name: body for name, body, _, _ in OPERATOR_CASES}}
    for name, body in sources.items():
        (directory / f"{name}.tla").write_text(f"---- MODULE {name} ----\n{body}\n====\n",
                                               encoding="utf-8")


def check_sany(staging, work):
    classes = staging["build_sany"](work)
    cases = [(name, expected) for name, _, _, expected in OPERATOR_CASES]
    cases.extend((name, None) for name in ["Memory", "MemoryHost", "WriteThroughCache"])
    for name, expected in cases:
        result = subprocess.run(
            ["java", "-cp", classes, "tla2sany.SANY", "-error-codes", f"{name}.tla"],
            cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30,
        )
        if expected is None:
            correct = result.returncode == 0 and f"Semantic processing of module {name}" in result.stdout
        else:
            correct = result.returncode != 0 and expected in result.stdout
        if not correct:
            raise RuntimeError(f"Unexpected SANY result for {name}:\n{result.stdout}")
    print(f"Pinned SANY semantic and level verdicts passed for {len(cases)} parsed roots", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sany", action="store_true", help="also run the pinned SANY semantic oracle")
    args = parser.parse_args()
    lake = os.environ.get("LAKE", "lake")
    staging = runpy.run_path(str(HERE.parent / "tla-parser" / "check.py"))
    if staging["REVISION"] != REVISION:
        raise RuntimeError("review the vmem bridge after the parser fixture revision changes")
    subprocess.run(
        [lake, "build", "--wfail", "+Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs",
         "+Silmaril.Logic.Temporal.TLA.Resolution.Instances.Defs",
         "+Silmaril.Logic.Temporal.TLA.DataElab.Assumptions.Defs",
         "+Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Examples",
         "+Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source.Thms",
         "+Silmaril.Logic.Temporal.TLA.DataElab.Collections.Tagged",
         "+Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Thms"],
        cwd=ROOT,
        check=True,
    )
    with tempfile.TemporaryDirectory(prefix="silmaril-tla-vmem-") as temporary:
        directory = Path(temporary)
        for name, sha256 in STANDARD.items():
            standard = f"src/tla2sany/StandardModules/{name}.tla"
            staging["download"](f"{staging['RAW']}/{standard}", directory / f"{name}.tla", sha256)
        for name, sha256 in {**MEMORY, "WriteThroughCache": SHA256}.items():
            source = Path(SOURCE).with_name(f"{name}.tla")
            staging["download"](f"{staging['RAW']}/{source}", directory / source.name, sha256)
        (directory / "MemoryHost.tla").write_bytes((HERE / "MemoryHost.tla").read_bytes())
        stage_operator_cases(directory)
        subprocess.run(
            [lake, "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", "--run",
             str(HERE / "WriteThroughCache.lean"), str(directory), REVISION,
             *(arg for name, _, expected, _ in OPERATOR_CASES for arg in (name, expected))],
            cwd=ROOT,
            check=True,
        )
        subprocess.run(
            [lake, "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
             str(HERE / "TemporalReplay.lean")],
            cwd=ROOT,
            env={**os.environ, "SILMARIL_TLA_MEMORY_FIXTURES": str(directory)},
            check=True,
        )
        if args.sany:
            check_sany(staging, directory)


if __name__ == "__main__":
    main()
