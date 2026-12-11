#!/usr/bin/env python3
"""Re-check pinned lem -lem output and replay the two independent links in Lean."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from check import ROOT, URL, fetch, run


def inputs(pin):
    manual = (pin / "doc/manual/refactoring.md").read_text().splitlines(keepends=True)

    def display(start, end):
        return "".join(line.removeprefix("    ") for line in manual[start - 1:end])

    yield "inline", ("val other_existing_function : bool -> bool -> bool\n"
                     "let other_existing_function y z = y\n"
                     "val my_fun : bool -> bool -> bool -> bool\n" + display(20, 20) +
                     "val call : bool -> bool -> bool -> bool\n"
                     "let call a b c = my_fun a b c\nassert test : call false true false\n")
    yield "functions", ("let my_fun x y z = z\n" + display(15, 16) +
                        "let test a b c = my_fun a b c\nassert yes : test false false true\n")
    yield "modules", ("module MyMod = struct\n  let keep a b = a\nend\n"
                      "declare {lem} rename module MyMod = NewMod\n"
                      "val call : bool -> bool -> bool\nlet call x y = MyMod.keep x y\n")
    yield "box", ("type box 'a = Empty | Box of 'a\n"
                  "val wrap : forall 'a. 'a -> box 'a\nlet lem_transform wrap x = Box x\n"
                  "val make : forall 'a. 'a -> box 'a\nlet make x = wrap x\n")
    yield "packet", ("type packet ''n 'a = Pack of vector 'a ''n\n"
                     "val relay : forall 'a. packet 2 'a -> packet 2 'a\nlet lem_transform relay xs = xs\n"
                     "val emit : forall 'a. packet 2 'a -> packet 2 'a\nlet emit xs = relay xs\n")
    yield "tag", ("type tag = Left | Right\nlet lem_transform yes = true\n"
                  "assert left : match Left with Left -> yes | Right -> false end\n")
    yield "selection", ("let keep b x = b\ndeclare {hol} rename function keep = ret\n"
                        "theorem always : forall x. keep true x\nlemma never : keep false ([] : list 'a)\n")
    types = display(10, 11) + "val copy : set nat -> set nat\nlet copy x = x\n"
    yield "missing", types
    yield "sets", "open import Prelude\n" + types
    yield "nat", "open import Prelude\n" + types.replace("set nat", "nat")
    library = (pin / "library/transform.lem").read_text().splitlines(keepends=True)
    yield "num", "".join(library[20:22]) + "val copy : num -> num\nlet copy x = x\n"
    lists = (pin / "library/list.lem").read_text().splitlines(keepends=True)
    sig = " : forall 'a 'b. ('a -> 'b -> 'b) -> list 'a -> 'b -> 'b\n"
    yield "fold", ("".join(lists[338:344]) + "val fold_right" + sig + library[208] +
                   "val call" + sig + "let call f l x = fold_right f l x\n")
    for name, binder in [("safe", "a"), ("capture", "y")]:
        yield name, ("val choose : bool -> bool -> bool\nlet choose a b = a\n"
                     "val first : bool -> bool -> bool\nlet lem_transform first x y = choose x y\n"
                     f"val partial : bool -> bool -> bool\nlet partial {binder} = first {binder}\n"
                     "assert positive : partial true false\nassert negative : partial false true\n")


# Require evidence that the selected transformations actually ran.
CHANGES = {
    "inline": "let call a b c=  other_existing_function b c",
    "box": "let make x=  Box x",
    "packet": "let emit xs=  xs",
    "tag": "assert left : match Left with Left -> true | Right -> false end",
    "fold": "let call f l x=  foldr f x l",
    "sets": "val copy : SET NAT NAT -> SET NAT NAT",
    "num": "val copy : nat -> nat",
    "nat": "val copy : NAT -> NAT",
    "safe": "let partial a=  (fun y->choose a y)",
}

# Re-check the untouched output first. Every manual repair is a distinct candidate.
ERRORS = {"functions": "unbound name: my_fun", "modules": "unbound module name or variable: NewMod",
          "missing": "unbound type constructor: SET"}


def candidates(name, raw):
    yield name, raw
    if name == "functions":
        yield "functions_fixed", raw.replace("declare {lem} rename function my_fun = my_fun'\n", "")
    if name == "modules":
        text = raw.replace("module MyMod = struct", "module NewMod = struct")
        yield "modules_fixed", text.replace("declare {lem} rename module MyMod = NewMod\n", "")
    if name == "capture":
        yield "capture_fixed", raw.replace("fun y->choose y y", "fun z->choose y z")


def proof(case, target, src, dst, imports):
    header = f"""module

import Silmaril.Logic.Lem.Directives.Refactoring.Examples
-- Reduce the module rename with the existing String.capitalize implementation.
import all Init.Data.String.Modify
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Directives.Refactoring.Thms
open Silmaril.Logic.Lem Elaboration Shallow Directives.Refactoring
set_option maxRecDepth 131072
set_option maxHeartbeats 8000000

def src := lem_files% [{imports}"example.lem" => {json.dumps(src)}]
def dst := lem_files% [{imports}"example.lem" => {json.dumps(dst)}]
def plan := success (Standard.prepare .{target} src.val) (by lem_rfl)
"""
    if case in ("modules", "missing"):
        return "link refused", header + """
def original := src.start plan.val (by lem_rfl)
example : (linkFilesWith plan.val.rules plan.val.types plan.val.hooks dst.val).isOk = false := by lem_rfl
"""
    header += """
def linked := Relinked.parsed src dst plan (by lem_rfl) (by lem_rfl)
abbrev b := linked.val
def names := renames src.val
"""
    fixtures = {"functions_fixed": "Rename", "sets": "SetAlias", "capture": "Capture",
                "box": "Box", "packet": "Packet"}
    if case in fixtures:
        fixture = fixtures[case]
        header += f"""
def texts {{s : Sources}} (_ : Parsed s) := s
example : texts src = texts Directives.Refactoring.Examples.{fixture}.src := rfl
example : texts dst = texts Directives.Refactoring.Examples.{fixture}.dst := rfl
"""
    if case == "capture":
        return "refuted", header + """
example : (b.validate names).isOk = false := by lem_rfl
def p := lem_claim% b.before ["Example", "positive"]
def q := lem_claim% b.after ["Example", "positive"]
theorem flipped : p.claim.run = true ∧ q.claim.run = false := ⟨by lem_rfl, by lem_rfl⟩
example : (lem_claim% b.before ["Example", "negative"]).claim.run = false := by lem_rfl
example : (lem_claim% b.after ["Example", "negative"]).claim.run = true := by lem_rfl
def x := lem_goal% b.before ["Example", "positive"]
def y := lem_goal% b.after ["Example", "positive"]
theorem refuted : ¬ b.Validated names := by
  rw [show names = [] by lem_rfl]
  exact fun h => Bool.noConfusion (flipped.1.symm.trans
    ((h.concrete x y (c := p.claim) (d := q.claim) (by lem_rfl) (by lem_rfl)).trans flipped.2))
"""
    return "validated", header + """
theorem validated : b.Validated names := ((b.validate names).toOption.get (by lem_rfl)).down
"""


def replay(work, pin):
    run("make", "lem", cwd=pin)
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Directives.Refactoring.Tests")
    for name, src in inputs(pin):
        root = work / name
        root.mkdir()
        imports = ""
        if name in ("sets", "nat"):
            pre = "type NAT = nat\ntype SET 'a 'b = set 'a\n"
            (root / "prelude.lem").write_text(pre)
            imports = f'"prelude.lem" => {json.dumps(pre)}, '
        (root / "example.lem").write_text(src)
        lem = [pin / "lem", "-wl", "ign"]
        run(*lem, "-lem", "example.lem", cwd=root)
        raw = (root / "example-processed.lem").read_bytes().decode()
        if name in CHANGES and CHANGES[name] not in raw.splitlines():
            raise SystemExit(f"missing transformation for {name}")
        for case, dst in candidates(name, raw):
            out = root / case
            out.mkdir()
            (out / "example.lem").write_bytes(dst.encode())
            if imports:
                shutil.copyfile(root / "prelude.lem", out / "prelude.lem")
            p = subprocess.run([*lem, "-i", "example.lem"], cwd=out, capture_output=True, text=True)
            error = ERRORS.get(case)
            if p.returncode != int(error is not None) or (error and error not in p.stderr):
                raise SystemExit(f"unexpected upstream re-check for {case}: {p.stderr}")
            for t in ("hol", "isabelle"):
                result, text = proof(case, t, src, dst, imports)
                file = out / f"{t}.lean"
                file.write_text(text)
                subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", file],
                               cwd=ROOT, check=True)
                print(f"{case} · upstream {error or 'ok'} · {t} {result}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("remote", nargs="?", default=URL, help="Git remote containing the Lem pin")
    parser.add_argument("--out", type=Path, help="keep the sources, outputs and proofs in a new directory")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        pin = fetch(Path(d), args.remote)
        work = args.out.resolve() if args.out else Path(d) / "outputs"
        work.mkdir()
        replay(work, pin)
