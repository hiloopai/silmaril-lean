#!/usr/bin/env python3
"""Check ordering source links in Lean and optionally replay the printed propositions in HOL4 and Isabelle."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check import REV, URL, fetch, run
from coverage import TARGETS, driver_environment, reference
from structural import CLIENTS, source
from structural_native import HOL_REV, ISA_REV, ISA_AUDIT, emit

LABELS = ("absent first last payload coarse distinguish left right before after nested "
          "hetero_option hetero_left hetero_right").split()
FALSE = {"coarse", "before", "hetero_right"}

NATIVE = ("proved 14 original assertions, 11 altered assertions, the negations of "
          + ", ".join(sorted(FALSE)) + ", and both homogeneous equality criteria")

ISA_LAWS = r"""
lemma option_all: "(\<forall>x. P x) \<longleftrightarrow> (P None \<and> (\<forall>z. P (Some z)))"
  by (metis option.exhaust)
lemma sum_all: "(\<forall>x. P x) \<longleftrightarrow> ((\<forall>a. P (Inl a)) \<and> (\<forall>b. P (Inr b)))"
  by (metis sum.exhaust)
lemma maybe_eq_iff:
  "(\<forall>x y. (maybeCompare f x y = EQ) \<longleftrightarrow> (x = y)) \<longleftrightarrow>
    (\<forall>x y. (f x y = EQ) \<longleftrightarrow> (x = y))"
  by (simp add: option_all)
lemma either_eq_iff:
  "(\<forall>x y. (either_setElemCompare f g x y = EQ) \<longleftrightarrow> (x = y)) \<longleftrightarrow>
    ((\<forall>x y. (f x y = EQ) \<longleftrightarrow> (x = y)) \<and> (\<forall>x y. (g x y = EQ) \<longleftrightarrow> (x = y)))"
  by (simp add: sum_all)
"""

HOL_LAWS = r"""
val _ = verify "maybe_eq_iff"
  ``(!x y. (maybeCompare f x y = EQUAL) <=> (x = y)) <=>
    (!x y. (f x y = EQUAL) <=> (x = y))``
val _ = verify "either_eq_iff"
  ``(!x y. (either_setElemCompare f g x y = EQUAL) <=> (x = y)) <=>
    ((!x y. (f x y = EQUAL) <=> (x = y)) /\ (!x y. (g x y = EQUAL) <=> (x = y)))``
"""


def altered(text):
    for old, new in [("boolCompare (f false) (g false)", "boolCompare (f true) (g true)"),
                     ("assert before : lt", "assert before : gt"),
                     ("boolCompare b (f true)", "boolCompare b (f false)")]:
        if text.count(old) != 1:
            raise SystemExit(f"mutation site changed: {old}")
        text = text.replace(old, new)
    return text


def goals(matches, negative):
    if [k for k, _ in matches] != LABELS:
        raise SystemExit("unexpected ordering client assertion inventory")
    return [(k, s, negative and k in FALSE) for k, s in matches]


def client(src, out, name, target):
    run(src / "bin/lem", target, "-wl", "ign", "-auxiliary_level", "all",
        "-outdir", out, name + ".lem", cwd=src, env=dict(os.environ, LEMLIB="library"))


def isabelle(src, work):
    if run("isabelle", "version", "-i", text=True).strip() != ISA_REV:
        raise SystemExit("expected Isabelle2026")
    out = work / "isa"
    out.mkdir()
    emit(src, out, "-isa", ["basic_classes", "maybe", "either"])
    for mod, prefixes in [("basic_classes", ["datatype ordering", "fun boolCompare"]),
                          ("maybe", ["fun maybeCompare"]), ("either", ["fun either_setElemCompare"])]:
        path = out / f"Lem_{mod}.thy"
        original = path.read_text()
        decls = []
        for prefix in prefixes:
            decl, = re.findall(r"^" + prefix + r" .*?(?=\n\s*\n)", original, re.M | re.S)
            decls.append(decl)
        imports = "Main" if mod == "basic_classes" else "Lem_basic_classes"
        path.write_text(f"theory Lem_{mod} imports {imports} begin\n" + "\n".join(decls) + "\nend\n")

    proved = {}
    for name in ["Client", "Altered"]:
        client(src, out, name.lower(), "-isa")
        path = out / (name + ".thy")
        body = path.read_text().split("\nbegin", 1)[1].rsplit("\nend", 1)[0]
        aux = (out / (name + "Auxiliary.thy")).read_text()
        matches = re.findall(r'^lemma (\w+)\s*:\s*"([^"]*)"', aux, re.M)
        proved[name.capitalize()] = {}
        for key, prop, refute in goals(matches, name == "Altered"):
            proved[name.capitalize()][key] = dict(printed=prop, negated=refute)
            statement = r"\<not> (" + prop + ")" if refute else prop
            body += f'\nlemma {key}: "{statement}"\n  by (simp add: yes_def no_def compareAt_def fb_def bf_def)\n'
        labels = LABELS
        if name == "Client":
            body += ISA_LAWS
            labels = [*labels, "maybe_eq_iff", "either_eq_iff"]
        body += ISA_AUDIT.replace("CHECKS", " ".join(labels))
        path.write_text(f"theory {name} imports Lem_maybe Lem_either begin\n{body}\nend\n")
    (out / "ROOT").write_text("session LemOrdering = HOL +\n  theories Client Altered\n")
    run("isabelle", "build", "-o", "quick_and_dirty=false", "-o", "skip_proofs=false", "-D", out)
    print(f"Isabelle {ISA_REV} {NATIVE}")
    return dict(revision=ISA_REV, proved=proved)


def hol4(src, work, hol):
    if run("git", "rev-parse", "HEAD", cwd=hol, text=True).strip() != HOL_REV:
        raise SystemExit("expected the pinned HOL4 checkout")
    out = work / "hol"
    out.mkdir()
    for dep in ["bool", "basic_classes"]:
        emit(src, out, "-hol", [dep], "auto")
    emit(src, out, "-hol", ["function", "tuple", "maybe", "either"])
    path = out / "lem_eitherScript.sml"
    text = path.read_text()
    if text.count("lem_listTheory ") != 1:
        raise SystemExit("unexpected Either imports")
    path.write_text(text.replace("lem_listTheory ", ""))
    proved = {}
    for name in ["client", "altered"]:
        client(src, out, name, "-hol")
        aux = (out / (name + "AuxiliaryScript.sml")).read_text()
        matches = re.findall(r'lem_assertion "(\w+)"\s*(``[^`]*``)', aux)
        script = f"""open HolKernel Parse boolLib bossLib
open lem_basic_classesTheory lem_maybeTheory lem_eitherTheory {name}Theory
val _ = new_theory "check_{name}"
fun verify label term =
  let val th = prove (term, simp [optionTheory.FORALL_OPTION, sumTheory.FORALL_SUM,
                      maybeCompare_def, either_setElemCompare_def, boolCompare_def,
                      lt_def, eq_def, gt_def, yes_def, no_def, compareAt_def, fb_def, bf_def])
  in if null (hyp th) andalso (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
        andalso aconv term (concl th) then () else raise Fail label end
"""
        proved[name.capitalize()] = {}
        for key, prop, refute in goals(matches, name == "altered"):
            proved[name.capitalize()][key] = dict(printed=prop, negated=refute)
            statement = f"(boolSyntax.mk_neg {prop})" if refute else prop
            script += f'val _ = verify "{key}" {statement}\n'
        if name == "client":
            script += HOL_LAWS
        (out / f"check_{name}Script.sml").write_text(script + "val _ = export_theory ()\n")
    run(hol / "bin/Holmake", "-I", hol / "src/sort", "check_clientTheory.uo", "check_alteredTheory.uo", cwd=out)
    print(f"HOL4 {HOL_REV} {NATIVE}")
    return dict(revision=HOL_REV, proved=proved)


def whole(src, filename):
    name = Path(filename).stem.capitalize()
    deps = "Basic_classes Bool Either Function List Maybe Num Tuple".split()
    for target in TARGETS:
        result, _ = reference(src, filename, target)
        if not result.get("emitted") or result["modules"] != sorted([name, *deps]):
            raise SystemExit(f"unexpected import closure or backend failure for {filename}: {result}")
    return [name, [[filename, (src / filename).read_text()], *(source(src, n.lower()) for n in deps)]]


def lean(src, work):
    # Compact source literals retain the pinned declaration lines. The two
    # empty imports need only their rename directives. No instance is added.
    def take(stem, *ranges):
        return source(src, stem, *ranges, compact=True)

    deps = [take("bool", (15, 19), (105, 110)), take("basic_classes", (5, 5), (86, 86), (280, 285)),
            take("function", (15, 16)), take("tuple", (7, 7)), take("list", (14, 14)),
            take("maybe", (9, 9), (15, 17), (60, 65)), take("either", (12, 12), (16, 18), (59, 65))]
    cases = []
    for filename in ("client.lem", "altered.lem"):
        text = (src / filename).read_text()
        if re.findall(r"^assert (\w+)\s*:", text, re.M) != LABELS:
            raise SystemExit(f"unexpected source inventory in {filename}")
        cases.append(deps + [[filename, text]])

    names = json.dumps([["Client", label] for label in LABELS])
    inputs = ",\n".join(f"{json.dumps(f)} => {json.dumps(s, ensure_ascii=False)}" for f, s in cases[0])
    path = work / "OriginalOrdering.lean"
    path.write_text(f"""module
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation
@[expose] public section
namespace Silmaril.Logic.Lem.OriginalOrdering
open scoped Shallow
set_option maxRecDepth 131072
def names : List Elaboration.Key := {names}
def parsed := lem_files% [{inputs}]
end Silmaril.Logic.Lem.OriginalOrdering
""", encoding="utf-8")
    batches = [whole(src, f) for f in ("client.lem", "altered.lem")]
    inputs_file = work / "inputs.json"
    inputs_file.write_text(json.dumps([cases[1], batches]))
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.CrossTarget.Compound.Tests")
    cmd = ["lake", "env", "lean", "-j1", "-s", "524288", "-DautoImplicit=false", "-DwarningAsError=true"]
    run(*cmd, f"--root={work}", "-o", path.with_suffix(".olean"), path)
    output = run(*cmd, "--run", CLIENTS / "Ordering.lean", inputs_file, text=True, env=driver_environment(work))
    client, mutation, *aligned = map(json.loads, output.splitlines())
    for (name, _), keys in zip(batches, aligned, strict=True):
        if keys != [[name, k] for k in LABELS]:
            raise SystemExit(f"missing or out-of-order whole-file comparisons for {name}")
    rows = [client, mutation]
    for name, row in zip(("Client", "Altered"), rows, strict=True):
        expected = [[[name, k], name == "Client" or k not in FALSE] for k in LABELS]
        if row != [expected, expected]:
            raise SystemExit(f"unexpected assertion names or values in {name}: {row}")
    print("Lean kernel checked both original links, the three schemes and the ordered assertion names")
    print("Mathematical profile aligned the three methods and 14 client obligations with eight full imports "
          "per client, without evaluating claims")
    print("Executable profile aligned all methods and claims. Both selections returned 14 true for Client "
          "and 11 true for Altered. False labels: " + ", ".join(sorted(FALSE)))
    return rows, {name: dict(files=[f for f, _ in files], aligned=keys)
                  for (name, files), keys in zip(batches, aligned, strict=True)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, nargs="?", help="optional local Lem mirror")
    parser.add_argument("--hol4", metavar="HOL", type=Path, help="built HOL4 checkout")
    parser.add_argument("--isabelle", action="store_true", help="use Isabelle2026 on PATH")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, str(args.repository.resolve()) if args.repository else URL)
        text = (CLIENTS / "ordering.lem").read_text()
        (src / "client.lem").write_text(text)
        (src / "altered.lem").write_text(altered(text))
        print(f"Lem {REV}")
        run("make", "bin/lem", cwd=src)
        rows, mathematical = lean(src, work)
        native = {}
        if args.hol4:
            native["hol4"] = hol4(src, work, args.hol4.resolve())
        if args.isabelle:
            native["isabelle"] = isabelle(src, work)
        if args.report:
            values = {name: dict(hol4=h, isabelle=i)
                      for name, (h, i) in zip(("Client", "Altered"), rows, strict=True)}
            data = dict(lem=REV, silmaril=run("git", "rev-parse", "HEAD", text=True).strip(),
                        mathematical=mathematical, evaluated=values, native=native)
            args.report.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as e:
        if e.stdout:
            print(e.stdout if isinstance(e.stdout, str) else e.stdout.decode(errors="replace"))
        raise
