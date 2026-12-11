#!/usr/bin/env python3
"""Check excluded inlines and representations against pinned Lem and both selections."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from check import HERE, REV, URL, fetch, run
from checkpoint import compiled_standard
from coverage import compiled_libraries, driver_environment

BASE = "val f : bool -> bool\nlet f x = x\nlet inline {ocaml} f x = "
CLASSES = "class (Tag 'a) val tag : 'a -> bool end\nclass (Req 'a) val req : 'a -> bool end\n"
INSTANCE = "instance (Req bool) let req x = x end\n"
SIGNED = "val test : forall 'a. Tag 'a => 'a -> bool\nlet test x = tag x\n"
USE = SIGNED + "let inline {ocaml} test x = req true\n"
REP = "val f : bool -> bool\nlet f x = x\ndeclare coq target_rep function "
REQ = SIGNED + "declare coq target_rep function test x = "
CASES = {
    "different_rep": (REP + "f x = false", True),
    "no_formals": (REP + "f = fun x -> x", True),
    "partial_rep": ("val f : bool -> bool -> bool\nlet f x y = y\n"
                    "declare ocaml target_rep function f x = fun y -> x", True),
    "rep_alias": ("val f [`keep`] : bool -> bool\nlet f x = x\ndeclare coq target_rep function keep x = x", True),
    "arity": (REP + "f x y = x", False),
    "wrong_subject": (REP + "g x = x", False),
    "wrong_type": (REP + "f x = fun y -> y", False),
    "rep_later": (REP + "f x = later\nlet later = true", False),
    "unused_dict": (CLASSES + REQ + "true", True),
    "unsatisfied": (CLASSES + REQ + "tag x", False),
    "resolved": (CLASSES + INSTANCE + REQ + "req true", True),
    "late_rep_instance": (CLASSES + REQ + "req true\n" + INSTANCE, False),
    "different": (BASE + "false", True),
    "missing": (BASE + "missing", False),
    "later": (BASE + "missing\nlet missing = true", False),
    "type": (BASE + "fun y -> y", False),
    "token": (BASE + "`I` x", False),
    "capture": ("val f : bool -> bool -> bool\nlet f x y = y\nlet inline {ocaml} f x = fun y -> x", True),
    "alias": ("val f [`keep`] : bool -> bool\nlet f x = x\nlet inline {coq} keep x = x", True),
    "early_instance": (CLASSES + INSTANCE + USE, True),
    "late_instance": (CLASSES + USE + INSTANCE, False),
    "no_instance": (CLASSES + USE, False),
}
FILES = ["bool.lem", "basic_classes.lem", "function.lem", "tuple.lem", "maybe.lem"]
SHARED = [("Bool.-->", 93, 0), ("Basic_classes.pairEqual", 321, 2), ("Function.id", 18, 0)]
HOL = [SHARED[0], ("Basic_classes.minByLessEqual", 232, 0), ("Basic_classes.maxByLessEqual", 236, 0),
       *SHARED[1:], ("Function.flip", 68, 0), ("Tuple.swap", 83, 0)]


def replacements(extended):
    shared = [("Basic_classes.defaultCompare", 175, 0, "unavailable")]
    hol = [("Maybe.isJust", 110, 0, "typed"), ("Maybe.isNothing", 123, 0, "typed")]
    if extended:
        shared.append(("Relation.relFromSet", 38, 2, "proved"))
        ops = ["Lnot", "Lor", "Lxor", "Land", "Lsl", "Lsr", "Asr"]
        lines = {32: [524, 535, 545, 555, 565, 575, 586], 64: [628, 638, 648, 658, 668, 678, 688]}
        for width, rows in lines.items():
            shared.extend((f"Word.int{width}{op}", line, 0, "refuted")
                          for op, line in zip(ops, rows, strict=True))
    return sorted(f"{target}\t{key}\t{line}\t{n}\t{label}"
                  for target, sites in [("hol", shared + hol), ("isabelle", shared)]
                  for key, line, n, label in sites)


def replay(src, work, compiled, extended=False):
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Directives.Inactive.Tests",
        "+Silmaril.Logic.Lem.Directives.Inactive.Replacement.Tests")
    libs = compiled_standard(work) if extended else compiled_libraries() if compiled else []
    env = driver_environment(work)
    tool = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", *libs, "--run",
            HERE / "directives/Inactive.lean"]

    def reference(directory, flag, names, good):
        r = subprocess.run([src / "bin/lem", flag, "-wl", "ign", "-auxiliary_level", "auto", "-outdir", work, *names],
                           cwd=directory, env=dict(os.environ, LEMLIB=str(src / "library")),
                           capture_output=True, text=True, timeout=120)
        if (good and r.returncode != 0) or (not good and (r.returncode != 1 or "Type error" not in r.stderr)):
            raise SystemExit(f"unexpected Lem result for {names} {flag}: {r.stderr}")

    expected = {}
    for name, (text, good) in CASES.items():
        file = f"probe_{name}.lem"
        (work / file).write_text(text + "\n", encoding="utf-8")
        expected[file] = str(good).lower()
        for flag in ["-hol", "-isa"]:
            reference(work, flag, [file], good)
    rows = run(*tool, work, *expected, text=True, env=env).splitlines()
    if rows != list(expected.values()):
        raise SystemExit(f"unexpected probe results: {rows}")
    print(f"Lem {REV}, both single checks and the strict pair agree on {len(rows)} probes.")

    files = FILES + (["num.lem", "list.lem", "set_helpers.lem", "set.lem", "relation.lem", "word.lem"] if extended else [])
    for flag in ["-hol", "-isa"]:
        reference(src / "library", flag, files, True)
    rows = run(*tool, src / "library", *files, text=True, env=env).splitlines()
    inline = [row for row in rows if row.count("\t") == 3]
    reps = [row for row in rows if row.count("\t") == 4]
    if len(rows) != len(inline) + len(reps) or sorted(reps) != replacements(extended):
        raise SystemExit(f"unexpected excluded replacements: {rows}")
    original = {name.split(".")[0].capitalize() for name in FILES}
    inline = [row for row in inline if row.split("\t")[1].split(".")[0] in original]
    wanted = [f"{target}\t{key}\t{line}\t{needs}" for target, sites in [("hol", HOL), ("isabelle", SHARED)]
              for key, line, needs in sites]
    if inline != wanted:
        raise SystemExit(f"unexpected excluded sites: {rows}")
    print("\n".join(rows))


def templates(src, work):
    """Compare formation separately from backend emission and carrier equality."""
    modules = "Silmaril.Logic.Lem.Directives.Inactive."
    run("lake", "build", "--wfail", "+" + modules + "TypeRep.Tests", "+" + modules + "Family.Tests")
    family = "val ident : forall 'a ''w. vector 'a ''w -> vector 'a ''w\nlet ident v = v\n"
    mixed = ("class (C 'a) val ok : 'a -> bool end\n"
             "val test : forall 'a ''w. C 'a; ''w >= 1 => vector 'a ''w -> bool\n"
             "let test v = ok v.[0]\n")
    record = "type row = <| flag : bool; other : bool |>\n"
    rep = "declare coq target_rep "
    # Keep the original line numbers and all six carrier operands.
    cmm = (src / "examples/cpp/cmm.lem").read_text().splitlines(keepends=True)
    cases = {
        "family": (family + rep + "function ident v = v", True),
        "inline_family": (family + "let inline {coq} ident v = v", True),
        "qualified": (mixed + rep + "function test v = true", True),
        "unsatisfied": (mixed + rep + "function test v = ok v.[0]", False),
        "qualified_inline": (mixed + "let inline {coq} test v = ok v.[0]", True),
        "other": (record + rep + "field flag r = r.other", True),
        "same": (record + rep + "field flag r = r.flag", True),
        "wrong_space": (record + rep + "function flag r = true", False),
        "wrong_type": (record + rep + "field flag r = r", False),
        "longer": (rep + "type vector 'a ''n = vector 'a (''n + 1)", True),
        "swapped": (rep + "type vector ''n 'a = vector 'a ''n", False),
        "cmm": ("\n" * 173 + "".join(cmm[173:197]), True),
    }
    expected = []
    paths = []
    for name, (text, good) in cases.items():
        path = work / (name + ".lem")
        path.write_text(text + "\n", encoding="utf-8")
        paths.append(path)
        expected.append(f"{path.name}\t{str(good).lower()}")
        for flag in ([], ["-hol"], ["-isa"]):
            r = subprocess.run([src / "bin/lem", *flag, "-wl", "ign", path.name], cwd=work,
                               env=dict(os.environ, LEMLIB=str(src / "library")), capture_output=True,
                               text=True, timeout=120)
            if flag == ["-hol"] and good and text.startswith((family, mixed)):
                ok = r.returncode == 1 and "unimplemented feature Recursive function with nvars" in r.stderr
            elif good or name == "swapped":
                ok = r.returncode == 0
            else:
                ok = r.returncode == 1 and "Type error" in r.stderr
            if not ok:
                raise SystemExit(f"unexpected Lem result for {path.name} {flag}: {r.stderr}")
    for target in ["hol", "isabelle"]:
        for name, wrapper, line in [("tid", "tid", 188), ("location", "location", 192), ("cvalue", "location", 196)]:
            expected.append(f"{target}\t{line}\t{name}\t{wrapper}_ocaml\t1\tfalse")
            if target == "isabelle":
                expected.append(f"{target}\t{line + 1}\t{name}\t{wrapper}_hol\t0\ttrue")
    rows = run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", "--run",
               HERE / "directives/Substitutions.lean", *paths, text=True).splitlines()
    if rows != expected:
        raise SystemExit(f"unexpected template checks: {rows}")
    print(f"Lem {REV} accepts swapped kinds. HOL4 emission fails on four numeric probes.")
    print("\n".join(rows))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path, help="optional local Lem repository")
    parser.add_argument("--compiled", action="store_true", help="load the common linker's native libraries")
    parser.add_argument("--extended", action="store_true", help="compile Standard and include Relation, Word and their imports")
    parser.add_argument("--templates", action="store_true", help="also compare types, numeric families and fields")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, str(args.repository.resolve()) if args.repository else URL)
        run("make", "bin/lem", cwd=src)
        replay(src, work, args.compiled, args.extended)
        if args.templates:
            templates(src, work)
