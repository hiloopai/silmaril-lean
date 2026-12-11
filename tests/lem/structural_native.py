#!/usr/bin/env python3
"""Prove the pinned compiler's structural propositions in isolated native theories."""

import argparse
import os
from pathlib import Path
import re
import shutil
import tempfile

from check import REV, URL, fetch, run
from structural import ROOTS

HOL_REV = "b92a6db59ff2b41870fb3481adec0323bdb8803f"
ISA_REV = "096842708b28"
DEPS = {"bool": 22, "basic_classes": 9}


def emit(src, dest, flag, modules, level="all"):
    run(src / "bin/lem", flag, "-wl", "ign", "-auxiliary_level", level, "-outdir", dest,
        *("library/" + m + ".lem" for m in modules), cwd=src, env=dict(os.environ, LEMLIB="library"))


def inventory(src, name, labels, expected):
    text = (src / "library" / (name + ".lem")).read_text()
    assertions = re.findall(r"^assert (\w+)\s*:", text, re.M)
    if len(labels) != expected or len(set(labels)) != expected or not set(assertions) <= set(labels):
        raise SystemExit(f"incomplete emitted propositions for {name}: {labels}")
    return len(assertions)


def report_imports(assertions):
    closure = {**DEPS, "function": 0, "maybe": 23}
    if any(assertions[name] != count for name, count in closure.items()):
        raise SystemExit("unexpected Maybe import inventory")
    print(f"Proved all {sum(closure.values())} emitted assertions of the Maybe import closure. "
          f"That includes {sum(DEPS.values())} additional assertions from Bool and Basic_classes.")


ISA_PROOFS = {
    "maybe_def_lemma": "by (auto split: option.splits)",
    "isNothing_def_lemma": "by (auto split: option.splits)",
    "fromMaybe_def_lemma": "by (auto split: option.splits)",
    "map_def_lemma": "by (intro allI ext) (auto split: option.splits)",
    "bind_def_lemma": "by (auto split: option.splits)",
    "either_def_lemma": "by (auto split: sum.splits)",
    "partitionEither_def_lemma": "by (auto split: list.splits sum.splits prod.splits)",
    "eitherEqual_def_lemma": "by (intro ext) (auto simp: eitherEqualBy_def split: sum.splits)",
    "comb_def_lemma": "by (simp add: comp_def)",
}

ISA_EXTRA = {
    "function_extra": r"""
lemma description_empty: "The_opt (\<lambda>_. False) = None" by (simp only: The_opt_eq_none; blast)
lemma description_multiple: "p x \<and> p y \<and> x \<noteq> y \<longrightarrow> The_opt p = None"
  by (simp only: The_opt_eq_none; blast)
lemma description_single: "The_opt (\<lambda>y. x = y) = Some x" by (simp only: The_opt_eq_some; blast)
""",
    "function": r"""
lemma function_curry: "curry f a b = f (a,b)" by (simp add: curry_def)
lemma function_uncurry: "uncurry f x = case_prod f x" by (cases x) simp
""",
    "maybe": r"""
lemma just_agrees: "(case mb of Some _ \<Rightarrow> True | None \<Rightarrow> False) \<longleftrightarrow> mb \<noteq> None"
  by (cases mb) simp_all
lemma option_eq: "maybeEqualBy (=) x y = (x = y)"
  by (cases x; cases y) simp_all
lemma option_cmp: "maybeCompare f None None = EQ \<and> maybeCompare f None (Some y) = LT \<and>
    maybeCompare f (Some x) None = GT \<and> maybeCompare f (Some x) (Some y) = f x y"
  by simp
""",
    "either": r"""
lemma partition_eq: "sum_partition xs = (map projl (filter isl xs), map projr (filter (\<lambda>x. \<not> isl x) xs))"
  by (induction xs rule: sum_partition.induct) simp_all
lemma sum_cmp: "either_setElemCompare f g (Inl l) (Inr r) = LT \<and>
    either_setElemCompare f g (Inr s) (Inl t) = GT \<and>
    either_setElemCompare f g (Inl l) (Inl t) = f l t \<and>
    either_setElemCompare f g (Inr s) (Inr r) = g s r"
  by simp
""",
    "maybe_extra": r"""
lemma selector_iff:
  "(\<forall>z::'a option. (case z of Some v \<Rightarrow> v | None \<Rightarrow> failwith (''fromJust of Nothing'')) = Option.the z)
    \<longleftrightarrow> (failwith (''fromJust of Nothing'') = Option.the (None::'a option))"
  by (auto split: option.splits)
""",
}

ISA_AUDIT = r"""
ML_val \<open>
  fun verify th = if null (Thm_Deps.all_oracles [th]) andalso null (Thm.hyps_of th) andalso
    null (Thm.extra_shyps th) andalso null (Thm.tpairs_of th) andalso Thm.nprems_of th = 0
    then writeln (Thm.string_of_thm @{context} th)
    else error ("Unexpected dependency " ^ Thm.string_of_thm @{context} th);
  List.app verify @{thms CHECKS}
\<close>
"""


def isabelle(src, work):
    if run("isabelle", "version", "-i", text=True).strip() != ISA_REV:
        raise SystemExit("expected Isabelle2026")
    out = work / "isa"
    out.mkdir()
    emit(src, out, "-isa", ROOTS)
    for dep in DEPS:
        emit(src, out, "-isa", [dep], "auto")
    shutil.copy(src / "isabelle-lib/LemExtraDefs.thy", out)
    basic = (out / "Lem_basic_classes.thy").read_text()
    ordering = basic[basic.index("datatype ordering "):].split(r"\<comment>", 1)[0]
    record = basic[basic.index("record 'a Ord_class"):].split(r"\<comment>", 1)[0]
    (out / "Basis.thy").write_text(f"theory Basis imports LemExtraDefs begin\n{ordering}\n{record}\nend\n")

    counts = dict(function=5, maybe=33, maybe_extra=1, function_extra=13, either=25, tuple=13)
    checked = 0
    assertions = {}
    for name, count in (counts | DEPS).items():
        # Use all emitted root declarations. Only the imports and proofs of the
        # new checking theory are local. Never rewrite an emitted proposition.
        text = (out / f"Lem_{name}.thy").read_text()
        body = text.split("\nbegin", 1)[1].rsplit("\nend", 1)[0]
        if name == "basic_classes":
            body = ""  # Basis already contains the generated ordering type and case functions.
        aux = (out / f"Lem_{name}Auxiliary.thy").read_text()
        goals = list(re.finditer(r'^lemma (\w+)\s*:\s*"([^"]*)"', aux, re.M))
        assertions[name] = inventory(src, name, [m[1] for m in goals], count)
        labels = []
        for match in goals:
            label = match[1]
            if label == "isJust_def_lemma":
                body += (r"ML_val \<open> if can (Syntax.read_prop @{context}) \<^verbatim>\<open>"
                         + match[2] + r'\<close> then error "expected syntax rejection" else () \<close>' + "\n")
            elif label != "fromJust_def_lemma":
                default = "by (auto simp: ordering_cases_def)" if name == "basic_classes" else "by auto"
                body += "\n" + match[0] + "\n" + ISA_PROOFS.get(label, default) + "\n"
                labels.append(label)
        checked += len(labels) if name in ROOTS else 0
        extra = ISA_EXTRA.get(name, "")
        labels.extend(re.findall(r"^lemma (\w+):", extra, re.M))
        body += extra + ISA_AUDIT.replace("CHECKS", " ".join(labels))
        (out / f"Check_{name}.thy").write_text(f"theory Check_{name} imports Basis begin\n{body}\nend\n")

    theories = " ".join("Check_" + name for name in [*ROOTS, *DEPS])
    (out / "ROOT").write_text('session LemStructural = HOL +\n  sessions "HOL-Combinatorics" "HOL-Library"\n'
                              + "  theories " + theories + "\n")
    run("isabelle", "build", "-o", "quick_and_dirty=false", "-o", "skip_proofs=false", "-D", out)
    print(f"Isabelle {ISA_REV} proved {checked}/{sum(counts.values())} emitted propositions, "
          f"including {sum(assertions[m] for m in ROOTS)} assertions. Rejected isJust_def_lemma syntax. "
          "Checked selector_iff separately from fromJust_def_lemma.")
    report_imports(assertions)


HOL_PROOFS = {
    "isJust_def_lemma": "Cases >> simp []",
    "isNothing_def_lemma": "Cases >> simp []",
    "maybe_def_lemma": "gen_tac >> Cases >> simp []",
    "isJustNothing": "simp [optionTheory.FORALL_OPTION]",
    "fromMaybe_def_lemma": "gen_tac >> Cases >> simp []",
    "map_def_lemma": "simp [FUN_EQ_THM, optionTheory.FORALL_OPTION]",
    "bind_def_lemma": "Cases >> simp []",
    "either_def_lemma": "gen_tac >> gen_tac >> Cases >> simp []",
    "curry_uncurry": "gen_tac >> Cases >> simp []",
}


def hol4(src, work, hol):
    if run("git", "rev-parse", "HEAD", cwd=hol, text=True).strip() != HOL_REV:
        raise SystemExit("expected the pinned HOL4 checkout")
    out = work / "hol"
    out.mkdir()
    for dep in DEPS:
        emit(src, out, "-hol", [dep], "auto")
    emit(src, out, "-hol", ROOTS)
    # Holmake builds the emitted Bool, Basic_classes, Function, Tuple and
    # Maybe scripts. Either uses no imported List operations in its three
    # definitions. The two extra files export only printer substitutions.
    either = (out / "lem_eitherScript.sml").read_text()
    decls = re.findall(r"val _ = Define `[^`]*`;", either)
    if len(decls) != 3:
        raise SystemExit("unexpected Either declaration inventory")
    failure, = re.findall(r"^val failwith_def = Define .*$", (src / "hol-lib/lemScript.sml").read_text(), re.M)
    template = Path(__file__).parent / "library/structural/native.sml"
    script = template.read_text().replace("(* INSERT_DECLARATIONS *)", "\n".join([*decls, failure]))

    counts = dict(function=5, maybe=33, maybe_extra=1, function_extra=13, either=24, tuple=13)
    checked = 0
    assertions = {}
    for name, count in (counts | DEPS).items():
        aux = (out / f"lem_{name}AuxiliaryScript.sml").read_text()
        goals = re.findall(r'(?:lem_assertion |store_thm\()"(\w+)",?\s*(``[^`]*``)', aux)
        assertions[name] = inventory(src, name, [label for label, _ in goals], count)
        for label, prop in goals:
            if label in ("THE_spec", "eitherEqual_def_lemma"):
                script += (f'val _ = ((ignore ({prop}); raise Fail "{label} was accepted")\n'
                           f'  handle HOL_ERR _ => print "{label} rejected\\n")\n')
            elif label != "fromJust_def_lemma":
                tac = HOL_PROOFS.get(label, "simp [partition_eq, pairTheory.SWAP_def, combinTheory.C_DEF, combinTheory.o_DEF]")
                if name == "basic_classes":
                    tac = "simp [ordering_cases_def, orderingIsLess_def, orderingIsEqual_def]"
                script += f'val _ = verify "{label}" {prop} ({tac})\n'
                checked += int(name in ROOTS)

    (out / "StructuralScript.sml").write_text(script + "val _ = export_theory ()\n")
    run(hol / "bin/Holmake", "-I", hol / "src/sort", "-I", hol / "src/string", "StructuralTheory.uo", cwd=out)
    print(f"HOL4 {HOL_REV} proved {checked}/{sum(counts.values())} emitted propositions, "
          f"including {sum(assertions[m] for m in ROOTS)} assertions. Rejected THE_spec and eitherEqual_def_lemma. "
          "Checked selector_iff separately from fromJust_def_lemma.")
    report_imports(assertions)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, nargs="?")
    parser.add_argument("--hol4", metavar="HOL", type=Path, help="built HOL4 checkout")
    parser.add_argument("--isabelle", action="store_true", help="use Isabelle2026 on PATH")
    args = parser.parse_args()
    if not (args.hol4 or args.isabelle):
        parser.error("choose --hol4, --isabelle or both")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, str(args.repository.resolve()) if args.repository else URL)
        run("make", "bin/lem", cwd=src)
        print(f"Lem {REV}")
        if args.hol4:
            hol4(src, work, args.hol4.resolve())
        if args.isabelle:
            isabelle(src, work)
