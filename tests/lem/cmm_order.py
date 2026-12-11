#!/usr/bin/env python3
"""Replay both complete Cmm links, the partial equations and the incompatible HOL4 order printer."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from check import HERE, URL, fetch, run
from checkpoint import compiled_standard
from coverage import driver_environment
from cmm_printers import CMM, HOL, HOL_REV, emit, pinned, replay

CALLER = "3e4e193af18627adaab6fac46cd315e251cb8112c4e9d3674185220a32995643"


def check_signatures(src, out):
    """Check both the types and the actual leading arguments of the emitted functions."""
    cmd = [src / "lem", "-wl", "ign", "-outdir", out, "-auxiliary_level", "none"]
    cpp = src / "examples/cpp"
    env = dict(os.environ, LEMLIB=str(src / "library"))
    text = run(*cmd, "-print_env", "cmm.lem", cwd=cpp, env=env, text=True)
    printed = " ".join(text.split())
    run(*cmd, "-ocaml", "cmm.lem", HERE / "standard/cmm_instances.lem", cwd=cpp, env=env)
    emitted = (out / "cmm.ml").read_text(encoding="utf-8")
    caller = (out / "cmm_instances.ml").read_text(encoding="utf-8")
    for name, needs, body in (
        ("consistent_hb", [("Eq", "a"), ("SetType", "a")],
         "('c * 'b * (list (string * (set ('a * 'a))))) -> bool"),
        ("compose", [("Eq", "a"), ("SetType", "b"), ("SetType", "c")],
         "(set ('b * 'a)) -> (set ('a * 'c)) -> set ('b * 'c)"),
    ):
        context = " ".join(f"(Basic_classes.{cls} '{var})" for cls, var in needs)
        if printed.count(f"val {name} : forall 'a 'b 'c. {context} => {body}") != 1:
            raise ValueError(f"unexpected compiler signature of Cmm.{name}")
        args = re.findall(rf"^let {name}\s+((?:dict_\w+\s+)*)", emitted, re.MULTILINE)
        expected = [f"dict_Basic_classes_{cls}_{var}" for cls, var in needs]
        if len(args) != 1 or args[0].split() != expected:
            raise ValueError(f"unexpected emitted dictionary arguments of Cmm.{name}")
        # The middle of compose and the relation element of consistent_hb are nat.
        types = {"a": "nat", "b": "bool", "c": "Num_int"} if name == "compose" else {"a": "nat"}
        actual = re.findall(rf"\bCmm\.{name}\s+((?:instance_\w+\s+)*)", caller)
        expected = [f"instance_Basic_classes_{cls}_{types[var]}_dict" for cls, var in needs]
        if len(actual) != 1 or actual[0].split() != expected:
            raise ValueError(f"unexpected caller dictionaries for Cmm.{name}")
    print("Pinned compiler confirmed both schemes, the emitted dictionary order and the caller instances.")


def native(src, out, hol):
    if run("git", "rev-parse", "HEAD", cwd=hol, text=True).strip() != HOL_REV:
        raise ValueError("expected the pinned HOL4 checkout")
    emit(src, out)
    check_signatures(src, out)
    cpp = src / "examples/cpp"
    (cpp / "order_use.lem").write_text(
        "open import Pervasives Cmm\n"
        "val probe : set bool -> set (bool * bool) -> bool\n"
        "let probe s r = strict_total_order_over s r\n"
    )
    run(src / "lem", "-wl", "ign", "-auxiliary_level", "none", "-outdir", out,
        "-hol", "cmm.lem", "order_use.lem", cwd=cpp, env=dict(os.environ, LEMLIB=str(src / "library")))
    if b"strict_linear_order" in pinned(out / "cmmScript.sml", HOL):
        raise ValueError("unexpected use of the printer inside Cmm")
    caller = pinned(out / "order_useScript.sml", CALLER)
    if b"(strict_linear_order s r)" not in caller:
        raise ValueError("unexpected argument order")
    replay(out, hol)
    shutil.copy(HERE / "standard/cmmOrderScript.sml", out)
    make = hol / "bin/Holmake"
    run(make, "cmmOrderTheory.uo", cwd=out)
    failure = subprocess.run([make, "order_useTheory.uo"], cwd=out, capture_output=True)
    log = failure.stdout + failure.stderr
    if not failure.returncode or b"type-analysis" not in log or b"LocA (13, 72)" not in log:
        raise ValueError("expected a HOL4 typing error at the first actual argument")
    print("HOL4 proved the comparison, partial equations and composition, and rejected the order printer at the Boolean caller.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", type=Path, help="local Lem Git repository")
    parser.add_argument("--hol4", type=Path, help="also replay the generated scripts in a built HOL4 checkout")
    args = parser.parse_args()
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Standard.Cmm.Tests",
        "+Silmaril.Logic.Lem.Standard.Cmm.Parameters.Tests", "+Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Linked")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, str(args.repo.resolve()) if args.repo else URL)
        pinned(src / "examples/cpp/cmm.lem", CMM)
        env, libs = driver_environment(work), compiled_standard(work)

        def validate(t):
            return run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                       *libs, "--run", HERE / "standard/Cmm.lean", t, src, env=env, text=True)

        with ThreadPoolExecutor(2) as pool:
            for result in pool.map(validate, ("hol", "isabelle")):
                print(result, end="")
        if args.hol4:
            out = work / "out"
            out.mkdir()
            native(src, out, args.hol4.resolve())


if __name__ == "__main__":
    main()
