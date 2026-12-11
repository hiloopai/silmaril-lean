#!/usr/bin/env python3
"""Check indexed registrations and compare family priority with pinned Lem."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

from check import HERE, REV, URL, fetch, run


def replay(work, src):
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Directives.Family.Priority.Tests",
        "+Silmaril.Logic.Lem.Directives.Family.Indexed.Tests")
    files = dict(json.loads(run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                                "--run", HERE / "directives/Priority.lean")))
    for name, text in files.items():
        (work / name).write_text(text, encoding="utf-8")

    def emit(name, target):
        result = subprocess.run([src / "bin/lem", "-lib", src / "library", "-" + target, name + ".lem"],
                                cwd=work, capture_output=True, text=True, check=True)
        path = name + "Script.sml" if target == "hol" else name.capitalize() + ".thy"
        return (work / path).read_text(encoding="utf-8"), result.stderr

    # These are the same complete files as the kernel registrations.
    # Successful generation supplies no proof of the constructor laws.
    for target in ("hol", "isa"):
        box, _ = emit("box", target)
        qualified, _ = emit("test", target)
        field = "(bool,(* 'n *)) vector" if target == "hol" else "(bool, ''n) vector"
        if field not in " ".join(box.split()) or "Box" not in box:
            raise SystemExit(f"unexpected indexed constructor on {target}")
        if "dict_Test_Test_a" not in qualified or "test_method" not in qualified:
            raise SystemExit(f"missing dictionary application on {target}")
        print("box and qualified wrap", target, "accepted")
    for name in ("mixed", "restricted"):
        emit(name, "isa")
        try:
            emit(name, "hol")
        except subprocess.CalledProcessError as error:
            if "unimplemented feature Recursive function with nvars" not in error.stderr:
                raise
        else:
            raise SystemExit(f"expected pinned HOL4 numeric function limitation in {name}")
        print(name, "isa accepted, hol numeric function unimplemented")

    # Check named declarations without backend generation. The direct
    # match is a reference-only input. The other four come from Lean.
    (work / "named.lem").write_text("""type box ''n = | Box of vector bool ''n
val foldBox : forall ''n 'r. box ''n -> (vector bool ''n -> 'r) -> 'r
let foldBox b f = match b with Box x -> f x end
declare {hol; isabelle} pattern_match exhaustive box ''n = [Box] foldBox
""", encoding="utf-8")
    (work / "arity.lem").write_text(files["boxcase.lem"].replace("inexhaustive", "exhaustive"),
                                     encoding="utf-8")
    expected = {"wrongcase": "type of arguments", "arity": "number of given constructors"}
    for name in ("named", "boxcase", "choice", "choosecase", *expected):
        result = subprocess.run([src / "bin/lem", "-lib", src / "library", "-i", name + ".lem"],
                                cwd=work, capture_output=True, text=True, timeout=30)
        if name in expected:
            if result.returncode != 1 or "invalid constructor family: " + expected[name] not in result.stderr:
                raise SystemExit(f"expected a family type error for {name}")
        else:
            result.check_returncode()
        print(name, "typechecker", "rejected" if name in expected else "accepted")

    # Moving the second registration after the matches in one file
    # still affects the backend's choice. Keep definitions and arms.
    _, both, single, _ = files["registry.lem"].splitlines()
    _, *rows = files["client.lem"].replace("Flags.", "").splitlines()
    late = "\n".join([files["flags.lem"], both, *rows, single])
    (work / "late.lem").write_text(late, encoding="utf-8")
    qualified = files["client.lem"].replace("open import Flags Registry", "import Registry Flags")
    qualified = qualified.replace("with yes ->", "with Flags.yes ->")
    (work / "qualified.lem").write_text(qualified, encoding="utf-8")
    for name in ("client", "qualified", "late"):
        for target in ("hol", "isa"):
            output, _ = emit(name, target)
            hits = re.findall(r"(?<![\w$.])((?:flags\$|Flags\.)?(?:single|both))\s+b\s+(T F|True False)\b", output)
            ops = ["single", "both"] if target == "hol" else ["both", "both"]
            if name == "qualified":
                ops = [("flags$" if target == "hol" else "Flags.") + op for op in ops]
            elif name == "client" and target == "hol":
                # Registry.single shadows the imported eliminator's spelling.
                ops[0] = "flags$single"
            if hits != [(op, "T F" if target == "hol" else "True False") for op in ops]:
                raise SystemExit(f"unexpected choices in {name} on {target}: {hits}")
            print(name, target, *[op for op, _ in hits])

    # A later registration can replace a split, but the parser/typechecker
    # has already classified this bare occurrence as a variable.
    premature = "\n".join([files["flags.lem"], rows[0], both, single])
    (work / "premature.lem").write_text(premature, encoding="utf-8")
    for target in ("hol", "isa"):
        output, warning = emit("premature", target)
        if "unused variable: 'yes'" not in warning or "redundant pattern: '_'" not in warning:
            raise SystemExit(f"expected binder and unreachable wildcard on {target}")
        if re.search(r"(both|single)\s+b\s+(T F|True False)\b", output):
            raise SystemExit(f"unexpected call for unregistered head on {target}")
        print("premature", target, "binder")

    # Lem emits a raw match with a warning when no family covers the
    # column. This output supplies no certificate for a case split.
    (work / "mask.lem").write_text("""type bit = Yes | No
declare {hol} pattern_match inexhaustive bit = [ Yes ]
let f b = match b with Yes -> true | No -> false end
""", encoding="utf-8")
    for target in ("hol", "isa"):
        output, warning = emit("mask", target)
        if ("could not compile the following list of patterns" in warning) != (target == "hol"):
            raise SystemExit(f"unexpected default family diagnostic on {target}")
        if target == "hol" and "case b of Yes => T | No => F" not in " ".join(output.split()):
            raise SystemExit("expected original uncompiled column")
    print(f"Lem {REV} masked the datatype default only on HOL4.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, args.repository.resolve() if args.repository else URL)
        run("make", "bin/lem", cwd=src)
        replay(work, src)
