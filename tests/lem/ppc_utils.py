#!/usr/bin/env python3
"""Link intact PPC Utils and compare every export with the pinned Lem compiler."""

import argparse
import os
from pathlib import Path
import re
import shutil
import tempfile

from check import HERE, URL, fetch, run
from checkpoint import compiled_standard
from coverage import TARGETS, driver_environment
from structural_native import HOL_REV, ISA_REV


ROOT = "examples/ppcmem-model/machineDefUtils.lem"


def check_fixture(src):
    """Check both aliases and the three unsigned bodies in the kernel link."""
    lean = HERE.parents[1] / "Silmaril/Logic/Lem/Sugar/Examples/PPC/Down/Tests.lean"
    excerpt, = re.findall(r'"machineDefUtils[.]lem" => "([^"]+)"', lean.read_text(encoding="utf-8"))
    lines = (src / ROOT).read_text(encoding="utf-8").splitlines()
    wanted = lines[:1] + lines[69:76] + lines[97:115]
    if excerpt.splitlines() != [line.rstrip() for line in wanted]:
        raise ValueError("downward closure fixture differs from the pinned declarations")


def signatures(output):
    """Convert the printer's juxtaposed constraints to syntax the parser accepts."""
    section, = re.findall(r"^module MachineDefUtils = struct\n(.*?)^end$", output, re.M | re.S)
    values = re.findall(r"^  val ([\w']+) : (.*?)(?=^  val |\Z)", section, re.M | re.S)
    if len(values) != 34 or len(dict(values)) != 34:
        raise ValueError("unexpected compiler environment for Utils")
    types = ["import Basic_classes Maybe Relation"]
    for name, spec in values:
        sig = " ".join(spec.split())
        if " => " in sig:
            params, rest = sig.split(". ", 1)
            constraints, body = rest.split(" => ")
            needs = re.findall(r"\((Basic_classes\.\w+ '\w+)\)", constraints)
            if not needs or " ".join(f"({need})" for need in needs) != constraints:
                raise ValueError(f"unexpected class constraints for {name}")
            sig = f"{params}. {', '.join(needs)} => {body}"
        types.append(f"val {name} : {sig}")
    return "\n".join(types) + "\n"


def check_arguments(profiles, emitted):
    """Compare every emitted OCaml dictionary prefix with its ordered print_env profile."""
    code = re.sub(r"\(\*.*?\*\)", "", emitted, flags=re.S)
    expected = {}
    for name, constraints in re.findall(r"^val ([\w']+) : forall .*?\. (.*?) => ", profiles, re.M):
        needs = re.findall(r"Basic_classes\.(\w+) '(\w+)", constraints)
        expected[name] = [f"dict_Basic_classes_{c}_{i}" for c, i in needs]
    entries = re.findall(r"^let (?:rec )?([\w']+)((?:\s+dict_\w+)+)", code, re.M)
    actual = {name: args.split() for name, args in entries}
    if len(entries) != 27 or len(expected) != 27 or actual != expected:
        raise ValueError("OCaml dictionary arguments differ from the printed Utils profiles")


def reference(work, src):
    run("make", "bin/lem", cwd=src)
    references = []
    for target, flag in TARGETS.items():
        output = run(src / "bin/lem", flag, "-print_env", "-wl", "ign", "-outdir", work, ROOT,
                     cwd=src, env=dict(os.environ, LEMLIB="library"), text=True)
        names = re.findall(r"^module (\w+) = struct$", output, re.M)
        libs = sorted(p.relative_to(src).as_posix() for p in (src / "library").glob("*.lem")
                      if p.stem.capitalize() in names)
        expected = ["MachineDefUtils", *(Path(p).stem.capitalize() for p in libs)]
        if len(libs) != 28 or sorted(names) != sorted(expected):
            raise ValueError(f"unexpected library closure for {target}")
        references.append((libs, signatures(output)))
    if references[0] != references[1]:
        raise ValueError("different imports or ordered compiler profiles")
    # Check both printers' fold argument order without running either prover.
    for file, clause in [
        ("machineDefUtilsScript.sml", r"ITSET (\ x k . if f x then x INSERT k else k) xs {}"),
        ("MachineDefUtils.thy", r"Finite_Set.fold ((\<lambda> x k . if f x then Set.insert x k else k)) {} xs"),
    ]:
        clean = re.sub(r"\(\*.*?\*\)", "", (work / file).read_text(), flags=re.S)
        if " ".join(clean.split()).count(clause) != 1:
            raise ValueError(f"unexpected filter in {file}")
    run(src / "bin/lem", "-ocaml", "-wl", "ign", "-outdir", work, ROOT,
        cwd=src, env=dict(os.environ, LEMLIB="library"))
    check_arguments(references[0][1], (work / "machineDefUtils.ml").read_text(encoding="utf-8"))
    print("Both printers emitted Utils. OCaml agrees with all 27 qualified dictionary prefixes.", flush=True)
    return references[0]


def native(work, hol, isabelle):
    """Check the emitted equations in isolation, including termination of fix."""
    out = work / "sets"
    out.mkdir()

    def definitions(file, ordinary, loop, proof, names):
        text = (work / file).read_text(encoding="utf-8")

        def block(pattern):
            value, = re.findall(pattern, text, re.M | re.S)
            return value

        restrict, ran = names
        blocks = [block(ordinary.format(n)) for n in ("set_option_map", "set_filter", restrict, "domain0", ran)]
        blocks.extend([block(loop), proof])
        blocks.extend(block(ordinary.format(n)) for n in ("immediate_predecessors", "down_closure"))
        return "\n\n".join(blocks)

    if hol:
        if run("git", "rev-parse", "HEAD", cwd=hol, text=True).strip() != HOL_REV:
            raise ValueError("expected the pinned HOL4 checkout")
        # The old save_defn flag API changed. Prove the printed Hol_defn
        # directly instead of importing the unproved auxiliary termination goal.
        eqs = definitions("machineDefUtilsScript.sml", r"^val _ = Define `\s*\(\({}:.*?`;",
                          r'^ *val fix_defn = Hol_defn "fix" .*?`;',
                          'val (eq, _) = Defn.tprove (fix_defn, WF_REL_TAC `measure FST`);\n'
                          'val _ = save_thm ("fix_rw", eq);', ("restrict", "range0"))
        (out / "lem_relationScript.sml").write_text(
            'open HolKernel Parse boolLib bossLib;\nval _ = new_theory "lem_relation";\n'
            "val _ = type_abbrev (\"rel\", ``:'a # 'b -> bool``);\nval _ = export_theory();\n", encoding="utf-8")
        (out / "printedScript.sml").write_text(
            'open HolKernel Parse boolLib bossLib set_relationTheory lem_relationTheory;\n'
            'val _ = new_theory "printed";\n' + eqs + "\nval _ = export_theory();\n", encoding="utf-8")
        for file in ("utilsScript.sml", "downScript.sml"):
            shutil.copy(HERE / "sugar" / file, out)
        run(hol / "bin/Holmake", "utilsTheory.uo", "downTheory.uo", cwd=out)
        print("HOL4 proved finite filter, restriction and closure, unrestricted image and predecessors, "
              "and a missed infinite-chain path.")
    if isabelle:
        if run("isabelle", "version", "-i", text=True).strip() != ISA_REV:
            raise ValueError("expected Isabelle2026")
        eqs = definitions("MachineDefUtils.thy", r"^definition {} +:: .*?(?=\n\n)",
                          r"^function \(sequential,domintros\) +fix0 .*?^by pat_completeness auto$",
                          "termination fix0 by lexicographic_order", ("restrict0", "range"))
        (out / "Lem_relation.thy").write_text(
            "theory Lem_relation imports Main begin\n"
            "type_synonym ('a,'b) rel = \"('a \\<times> 'b) set\"\nend\n", encoding="utf-8")
        (out / "Printed.thy").write_text("theory Printed imports Lem_relation begin\n" + eqs + "\nend\n",
                                         encoding="utf-8")
        for file in ("Utils.thy", "Down.thy"):
            shutil.copy(HERE / "sugar" / file, out)
        (out / "ROOT").write_text("session LemPPCSets = HOL +\n  theories Utils Down\n", encoding="utf-8")
        run("isabelle", "build", "-o", "quick_and_dirty=false", "-o", "skip_proofs=false", "-D", out)
        print("Isabelle proved finite membership and closure, empty folds on infinite domains, "
              "and a missed edge on infinite endpoints.")


def check(work, remote, hol, isabelle):
    src = fetch(work, remote)
    check_fixture(src)
    libs, printed = reference(work, src)
    if hol or isabelle:
        native(work, hol, isabelle)
    spec = work / "profiles.lem"
    spec.write_text(printed, encoding="utf-8")
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Source",
        "+Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Consumer",
        "+Silmaril.Logic.Lem.Pattern.Partial.Linked.Substitution.Thms")
    env = driver_environment(work, coverage=True)
    print(run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", *compiled_standard(work),
              "--run", HERE / "partial/Linked.lean", "--utils", spec, src, *libs, ROOT, env=env, text=True), end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path)
    parser.add_argument("--hol4", type=Path, help="prove the emitted set equations with the pinned HOL4 checkout")
    parser.add_argument("--isabelle", action="store_true", help="prove the emitted set equations with Isabelle2026")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), str(args.repository.resolve()) if args.repository else URL,
              args.hol4.resolve() if args.hol4 else None, args.isabelle)
