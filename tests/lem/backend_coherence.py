#!/usr/bin/env python3
"""Compare the two pinned backends before and after a later instance registration."""

import argparse
import json
import os
from pathlib import Path
import re
import tempfile

from check import REV, URL, fetch, run

TESTS = "Silmaril.Logic.Lem.CrossTarget.Coherence.Tests"


def inputs(work):
    # Read exactly the strings that the kernel checked, including the file order.
    run("lake", "build", "--wfail", "+" + TESTS)
    file = work / "Inputs.lean"
    file.write_text(f"""module
import {TESTS}
meta import {TESTS}
import Lean.Data.Json
public def main : IO Unit := IO.println (Lean.toJson {TESTS}.inputs).compress
""", encoding="utf-8")
    files = json.loads(run("lake", "env", "lean", "-DwarningAsError=true", "-R", work, "--run", file))
    if [name for name, _ in files] != ["base.lem", "client.lem", "right.lem"]:
        raise SystemExit("expected the original source order")
    return files


def check_emission(src, work, files, later):
    work.mkdir()
    for name, text in files:
        (work / name).write_bytes(text.encode("utf-8"))
    run(src / "bin/lem", "-wl", "ign", "-hol", "-isa", "-no_dep_reorder",
        *(name for name, _ in files), cwd=work, env=dict(os.environ, LEMLIB=str(src / "library")))
    # Compare the complete bodies, including both dictionary binders and the selected slot.
    hol = (work / "clientScript.sml").read_text(encoding="utf-8")
    isa = (work / "Client.thy").read_text(encoding="utf-8")
    hol_bodies = re.findall(r"val _ = Define `([^`]+)`", hol)
    isa_bodies = re.findall(r"where\s+\\<open>(.*?)\\<close>", isa, flags=re.DOTALL)
    hol_expected = [
        "((pass:bool -> bool) b= (if b then T else F))",
        f"((fail:bool)= {'T' if later else 'F'})",
        "((swap:'a Flag_class -> 'b Flag_class -> 'a#'b -> bool)dict_Base_Flag_a dict_Base_Flag_b "
        r"p= ((\ (x, y) . dict_Base_Flag_a.keep_method x) p))",
    ]
    isa_expected = [
        "pass b = ( (if b then True else False))",
        f"fail = ( {later} )",
        r"swap dict_Base_Flag_a dict_Base_Flag_b p = ( ( ((\<lambda>x . "
        r"(case x of (x, y) =>(keep_method dict_Base_Flag_a) x ))) p))",
    ]
    for target, actual, expected in [("HOL4", hol_bodies, hol_expected), ("Isabelle", isa_bodies, isa_expected)]:
        if [" ".join(x.split()) for x in actual] != expected:
            raise SystemExit(f"unexpected {target} client definitions in {work.name}")
        print(f"{target} {work.name}: pass and swap unchanged, fail = {later}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", help="local upstream Lem repository")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        files = inputs(work)
        src = fetch(work, str(Path(args.repo).resolve()) if args.repo else URL)
        run("make", "bin/lem", cwd=src)
        print(f"Lem {REV}")
        check_emission(src, work / "before", files[:2], False)
        check_emission(src, work / "after", files, True)


if __name__ == "__main__":
    main()
