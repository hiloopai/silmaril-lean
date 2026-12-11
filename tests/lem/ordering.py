#!/usr/bin/env python3
"""Check ordering source links in Lean and optionally replay the printed propositions in HOL4 and Isabelle."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import ordering_schemas as schemas
from check import REV, URL, fetch, run
from coverage import TARGETS, driver_environment, reference
from structural import CLIENTS, source
from structural_native import HOL_REV, ISA_REV, ISA_AUDIT, emit

LABELS = ("absent first last payload coarse distinguish left right before after nested "
          "hetero_option hetero_left hetero_right").split()
FALSE = {"coarse", "before", "hetero_right"}

READERS = Path(__file__).parent / "emitted"
NATIVE = ("proved 14 original assertions, 11 altered assertions, the negations of "
          + ", ".join(sorted(FALSE)) + ", four heterogeneous Either equations and both homogeneous equality criteria")

ISA_LAWS = r"""
lemma either_rows:
  fixes f :: "'a \<Rightarrow> 'b \<Rightarrow> ordering" and g :: "'c \<Rightarrow> 'd \<Rightarrow> ordering"
  shows "Lem_either.either_setElemCompare f g (Inl a) (Inl b) = f a b"
    and "Lem_either.either_setElemCompare f g (Inr c) (Inr d) = g c d"
    and "Lem_either.either_setElemCompare f g (Inl a) (Inr d) = LT"
    and "Lem_either.either_setElemCompare f g (Inr c) (Inl b) = GT"
  by simp_all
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
val _ = verify "either_rows"
  ``!(f:'a -> 'b -> ordering) (g:'c -> 'd -> ordering) a b c d.
    (lem_either$either_setElemCompare f g (INL a) (INL b) = f a b) /\
    (lem_either$either_setElemCompare f g (INR c) (INR d) = g c d) /\
    (lem_either$either_setElemCompare f g (INL a) (INR d) = LESS) /\
    (lem_either$either_setElemCompare f g (INR c) (INL b) = GREATER)``
val _ = verify "maybe_eq_iff"
  ``(!x y. (maybeCompare f x y = EQUAL) <=> (x = y)) <=>
    (!x y. (f x y = EQUAL) <=> (x = y))``
val _ = verify "either_eq_iff"
  ``(!x y. (either_setElemCompare f g x y = EQUAL) <=> (x = y)) <=>
    ((!x y. (f x y = EQUAL) <=> (x = y)) /\ (!x y. (g x y = EQUAL) <=> (x = y)))``
"""


def instances(arrow):
    b = "bool"
    f = f"(bool {arrow} bool)"
    m = f"({f} option)"
    return [(f, f, b, b), (m, m, b, b), (f, b, b, f)]


def specialized(isa):
    arrow = r"\<Rightarrow>" if isa else "->"
    colon = "::" if isa else ":"
    op = "Lem_either.either_setElemCompare" if isa else "lem_either$either_setElemCompare"
    l, r, lt, gt = ("Inl", "Inr", "LT", "GT") if isa else ("INL", "INR", "LESS", "GREATER")
    for a, b, c, d in instances(arrow):
        f = f"(f {colon} {a} {arrow} {b} {arrow} ordering)"
        g = f"(g {colon} {c} {arrow} {d} {arrow} ordering)"
        for i, j, rhs in [(l, l, "f x y"), (r, r, "g x y"), (l, r, lt), (r, l, gt)]:
            yield f"{op} {f} {g} ({i} x) ({j} y) = {rhs}"


def isa_equations():
    goals = [f'lemma row{i}: "{eq}" by simp' for i, eq in enumerate(specialized(True))]
    names = " ".join(f"row{i}" for i in range(len(goals)))
    return "\n".join(goals) + r"""
ML_val \<open>
  fun branch th =
    let
      val tm = Readback.proposition th
      val (l, r) = HOLogic.dest_eq tm
      fun arg n = Var (the_single (filter (fn ((k,_),_) => k = n) (Term.add_vars tm [])))
      val close = fold_rev Term.lambda (map arg ["f", "g", "x", "y"])
      val goal = HOLogic.mk_Trueprop (HOLogic.mk_eq (close l, close r))
      val proof = Goal.prove @{context} [] [] goal
        (fn {context, ...} => simp_tac (fold Simplifier.add_simp [@{thm fun_eq_iff}, th] context) 1)
      val _ = if Thm.prop_of proof aconv goal then () else error "different sum equation"
      val (lhs, rhs) = HOLogic.dest_eq (Readback.proposition proof)
      fun side label t = Readback.row (["isabelle","equation",label,"-"] @
        Readback.typ (fastype_of t) @ Readback.expr t)
    in side "left" lhs ^ side "right" rhs end
  val _ = File.write (Path.append (Resources.master_directory @{theory}) (Path.basic "equations"))
    (String.concat (map branch @{thms ROWS}))
\<close>
""".replace("ROWS", names)


def hol_equations():
    rows = ",\n".join(f"``{eq}``" for eq in specialized(False))
    return r"""
val eqs = TextIO.openOut "equations"
fun branch tm =
  let val th = prove (tm, simp [either_setElemCompare_def])
      val _ = if aconv tm (proposition th) then () else raise Fail "different sum equation"
      fun arg n = case List.filter (fn v => fst (dest_var v) = n) (free_vars tm) of
                    [v] => v | _ => raise Fail "missing or ambiguous argument"
      val closed = List.foldr (fn (v,t) => ABS v t) th (map arg ["f","g","x","y"])
      val (l,r) = dest_eq (proposition closed)
      fun side label t = row (["hol","equation",label,"-"] @ typ (type_of t) @ expr [] t)
  in TextIO.output (eqs, side "left" l ^ side "right" r) end
val _ = List.app branch [ROWS]
val _ = TextIO.closeOut eqs
""".replace("ROWS", rows)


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


def isabelle(src, work, polymorphic=False):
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

    (out / "Readback.ML").write_text((READERS / "Readback.ML").read_text())
    proved = {}
    for name in ["Client", "Altered"]:
        client(src, out, name.lower(), "-isa")
        path = out / (name + ".thy")
        body = path.read_text().split("\nbegin", 1)[1].rsplit("\nend", 1)[0]
        path.write_text(f"theory {name} imports Lem_maybe Lem_either begin\n{body}\nend\n")
        path = out / (name + "Auxiliary.thy")
        aux = path.read_text()
        body = 'ML_file "Readback.ML"\n'
        matches = re.findall(r'^lemma (\w+)\s*:\s*"([^"]*)"', aux, re.M)
        proved[name.capitalize()] = {}
        for key, prop, refute in goals(matches, name == "Altered"):
            proved[name.capitalize()][key] = dict(printed=prop, negated=refute)
            statement = r"\<not> (" + prop + ")" if refute else prop
            body += f'\nlemma {key}: "{statement}"\n  by (simp add: yes_def no_def compareAt_def fb_def bf_def)\n'
        labels = LABELS
        if name == "Client":
            body += ISA_LAWS + isa_equations()
            if polymorphic:
                body += schemas.isa_script()
            labels = [*labels, "either_rows", "maybe_eq_iff", "either_eq_iff"]
        body += ISA_AUDIT.replace("CHECKS", " ".join(labels))
        flags = " ".join(k for k in LABELS if proved[name][k]["negated"])
        body += r"""
ML_val \<open>
  val _ = List.app (fn ty => if can Readback.typ ty then error "unsupported sum accepted" else ())
    [Type ("Other.sum", [HOLogic.boolT, HOLogic.boolT]), Type ("Sum_Type.sum", [HOLogic.boolT])]
  fun claim th =
    let
      val key = Readback.qualified (Thm_Name.print (Thm.get_name_hint th))
      val p = Readback.proposition th
      val t = if member (op =) (space_explode " " "FLAGS") (List.last key) then HOLogic.dest_not p else p
    in Readback.row (["isabelle","claim"] @ key @ Readback.typ (fastype_of t) @ Readback.expr t) end
  val _ = File.write (Path.append (Resources.master_directory @{theory}) (Path.basic "FILE"))
    (String.concat (map claim @{thms CLAIMS}))
\<close>
""".replace("FLAGS", flags).replace("FILE", name + ".rows").replace("CLAIMS", " ".join(LABELS))
        path.write_text(f"theory {name}Auxiliary imports {name} begin\n{body}\nend\n")
    (out / "ROOT").write_text("session LemOrdering = HOL +\n  theories ClientAuxiliary AlteredAuxiliary\n")
    run("isabelle", "build", "-o", "quick_and_dirty=false", "-o", "skip_proofs=false", "-D", out)
    print(f"Isabelle {ISA_REV} {NATIVE}")
    return dict(revision=ISA_REV, proved=proved, equations=read_equations(out / "equations"),
                **({"polymorphic": schemas.read(out)} if polymorphic else {}))


def hol4(src, work, hol, polymorphic=False):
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
val _ = new_theory "{name}Auxiliary"
{(READERS / "observe.sml").read_text().replace('"readback"', '"' + name.capitalize() + '.rows"')}
fun verify label term =
  let val th = prove (term, simp [optionTheory.FORALL_OPTION, sumTheory.FORALL_SUM,
                      maybeCompare_def, either_setElemCompare_def, boolCompare_def,
                      lt_def, eq_def, gt_def, yes_def, no_def, compareAt_def, fb_def, bf_def])
  in if null (hyp th) andalso (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
        andalso aconv term (concl th) then proposition th else raise Fail label end
fun observe label negative term =
  let val p = verify label (if negative then boolSyntax.mk_neg term else term)
      val t = if negative then boolSyntax.dest_neg p else p
  in TextIO.output (out, row (["hol","claim",current_theory (),label] @ typ (type_of t) @ expr [] t)) end
"""
        proved[name.capitalize()] = {}
        for key, prop, refute in goals(matches, name == "altered"):
            proved[name.capitalize()][key] = dict(printed=prop, negated=refute)
            script += f'val _ = observe "{key}" {str(refute).lower()} {prop}\n'
        if name == "client":
            script += HOL_LAWS + hol_equations()
            if polymorphic:
                script += schemas.hol_script()
        (out / f"{name}AuxiliaryScript.sml").write_text(script + """
val _ = TextIO.closeOut out
val _ = new_type ("sum", 2)
val foreign = mk_thy_type {Thy=current_theory (), Tyop="sum", Args=[bool,bool]}
val _ = if can typ foreign then raise Fail "foreign sum accepted" else ()
val _ = if can mk_thy_type {Thy="sum", Tyop="sum", Args=[bool]} then raise Fail "bad arity" else ()
val _ = export_theory ()
""")
    run(hol / "bin/Holmake", "-I", hol / "src/sort", "clientAuxiliaryTheory.uo", "alteredAuxiliaryTheory.uo", cwd=out)
    print(f"HOL4 {HOL_REV} {NATIVE}")
    return dict(revision=HOL_REV, proved=proved, equations=read_equations(out / "equations"),
                **({"polymorphic": schemas.read(out)} if polymorphic else {}))


def whole(src, filename):
    name = Path(filename).stem.capitalize()
    deps = "Basic_classes Bool Either Function List Maybe Num Tuple".split()
    for target in TARGETS:
        result, _ = reference(src, filename, target)
        if not result.get("emitted") or result["modules"] != sorted([name, *deps]):
            raise SystemExit(f"unexpected import closure or backend failure for {filename}: {result}")
    return [name, [[filename, (src / filename).read_text()], *(source(src, n.lower()) for n in deps)]]


def slices(src):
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

    return cases


def source_input(name, files):
    inputs = ",\n".join(f"{json.dumps(f)} => {json.dumps(s, ensure_ascii=False)}" for f, s in files)
    names = json.dumps([[name, label] for label in LABELS])
    return f"""module
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation
@[expose] public section
namespace Silmaril.Logic.Lem.OriginalOrdering
open scoped Shallow
set_option maxRecDepth 131072
def names : List Elaboration.Key := {names}
def parsed := lem_files% [{inputs}]
end Silmaril.Logic.Lem.OriginalOrdering
"""


LEAN = ["lake", "env", "lean", "-j1", "-s", "524288", "-DautoImplicit=false", "-DwarningAsError=true"]


def lean(src, work):
    cases = slices(src)
    path = work / "OriginalOrdering.lean"
    path.write_text(source_input("Client", cases[0]), encoding="utf-8")
    batches = [whole(src, f) for f in ("client.lem", "altered.lem")]
    inputs_file = work / "inputs.json"
    inputs_file.write_text(json.dumps([cases[1], batches]))
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.CrossTarget.Compound.Tests")
    run(*LEAN, f"--root={work}", "-o", path.with_suffix(".olean"), path)
    output = run(*LEAN, "--run", CLIENTS / "Ordering.lean", inputs_file, text=True, env=driver_environment(work))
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


def read_equations(path):
    fields = [line.split() for line in path.read_text().splitlines()]
    if len(fields) != 24:
        raise SystemExit("expected both sides of 12 native comparator equations")
    return list(zip(fields[::2], fields[1::2], strict=True))


def certificates(src, work, native, jobs, out=None):
    run("lake", "build", "--wfail",
        "+Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Tests",
        "+Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OptionCompare.Thms")
    if native:
        run("lake", "build", "--wfail",
            "+Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Branches.Targets",
            "+Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Thms",
            "+Silmaril.Logic.HOL4.FromLem.Datatype.Maybe.Defs")
    if any("polymorphic" in batch for batch in native.values()):
        run("lake", "build", "--wfail",
            "+Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Polymorphic.Tests")
    cases = slices(src)

    def replay(name, prover, directory, target):
        folder = work / (name + directory)
        folder.mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, [str(folder), os.getenv("LEAN_PATH")])))
        fields = []
        if prover in native:
            fields = [line.split() for line in (work / directory / (name + ".rows")).read_text().splitlines()]
            if [row[3] for row in fields] != LABELS:
                raise SystemExit(f"wrong exported assertion inventory for {prover}/{name}")
        bad = name == "Altered"
        quoted = source_input(name, cases[int(bad)]).replace("Lem.OriginalOrdering", "Lem.OrderingInput")
        quoted += f"""
namespace Silmaril.Logic.Lem.OrderingInput
def target := Surface.Target.{target}
def root := "{name}"
def bad := {str(bad).lower()}
def fields : List (List String) := {json.dumps(fields)}
end Silmaril.Logic.Lem.OrderingInput
"""
        (folder / "OrderingInput.lean").write_text(quoted, encoding="utf-8")
        modules = ["OrderingInput", "OrderingValues", "OrderingCertificate"]
        if prover in native:
            pairs = native[prover]["equations"]
            literals = ",\n".join(f"({json.dumps(x)}, {json.dumps(y)})" for x, y in pairs)
            (folder / "OrderingRows.lean").write_text(
                "module\n@[expose] public section\n"
                f"def equationsInput : List (List String × List String) := [\n{literals}]\n",
                encoding="utf-8")
            modules += ["OrderingReadback", "OrderingNative", "OrderingRows", "OrderingModel",
                        "OrderingConsumers", "OrderingBatch"]
            modules += ["OrderingIsabelle"] if target == "isabelle" else ["OrderingDeclarations", "OrderingHOL4"]
        if "polymorphic" in native.get(prover, {}):
            stream = json.dumps(native[prover]["polymorphic"])
            (folder / "OrderingSchemaInput.lean").write_text(
                f"module\n@[expose] public section\ndef schemaInput : List (List String) := {stream}\n",
                encoding="utf-8")
            modules += ["OrderingSchemaInput", "OrderingPolymorphic"]
        for mod in modules:
            path = folder / (mod + ".lean")
            if mod not in ("OrderingInput", "OrderingRows", "OrderingSchemaInput"):
                path.write_bytes((CLIENTS / path.name).read_bytes())
            run(*LEAN, f"--root={folder}", "-o", path.with_suffix(".olean"), path, env=env)
        if out:
            shutil.copytree(folder, out / folder.name)
        model = ", 12 equations and joint model" if prover in native else ""
        if "OrderingPolymorphic" in modules:
            model += ", principal equation comparison and six controls"
        print(f"Lean kernel checked {name}/{prover}: saved equations, 14 source values, "
              f"{len(fields)} typed readbacks{model}")
        return dict(client=name, target=prover, source_values=14, fields=fields)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = [pool.submit(replay, name, prover, directory, target)
                 for name in ("Client", "Altered")
                 for prover, directory, target in [("hol4", "hol", "hol"), ("isabelle", "isa", "isabelle")]]
        return [t.result() for t in tasks]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, nargs="?", help="optional local Lem mirror")
    parser.add_argument("--hol4", metavar="HOL", type=Path, help="built HOL4 checkout")
    parser.add_argument("--isabelle", action="store_true", help="use Isabelle2026 on PATH")
    parser.add_argument("--polymorphic", action="store_true",
                        help="also check the stored principal Either equations and binding controls")
    parser.add_argument("--report", type=Path)
    parser.add_argument("--out", type=Path, help="keep importable certificates in a new directory")
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=1,
                        help="maximum concurrent Lean ordering replays")
    args = parser.parse_args()
    if args.polymorphic and not (args.hol4 or args.isabelle):
        parser.error("--polymorphic requires --hol4 or --isabelle")
    if args.out:
        args.out.mkdir(parents=True, exist_ok=False)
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
            native["hol4"] = hol4(src, work, args.hol4.resolve(), args.polymorphic)
        if args.isabelle:
            native["isabelle"] = isabelle(src, work, args.polymorphic)
        kernel = certificates(src, work, native, args.jobs, args.out)
        if args.report:
            values = {name: dict(hol4=h, isabelle=i)
                      for name, (h, i) in zip(("Client", "Altered"), rows, strict=True)}
            data = dict(lem=REV, silmaril=run("git", "rev-parse", "HEAD", text=True).strip(),
                        mathematical=mathematical, evaluated=values, native=native, kernel=kernel)
            args.report.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as e:
        if e.stdout:
            print(e.stdout if isinstance(e.stdout, str) else e.stdout.decode(errors="replace"))
        raise
