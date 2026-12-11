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
    """Prove membership for the compiler's three self-contained equations."""
    out = work / "sets"
    out.mkdir()

    def definitions(file, pattern, restrict):
        text = (work / file).read_text(encoding="utf-8")
        blocks = []
        for name in ("set_option_map", "set_filter", restrict):
            eq, = re.findall(pattern.format(name), text, re.M | re.S)
            blocks.append(eq)
        return "\n\n".join(blocks)

    if hol:
        if run("git", "rev-parse", "HEAD", cwd=hol, text=True).strip() != HOL_REV:
            raise ValueError("expected the pinned HOL4 checkout")
        eqs = definitions("machineDefUtilsScript.sml", r"^val _ = Define `\s*\(\({}:.*?`;", "restrict")
        (out / "printedScript.sml").write_text(
            'open HolKernel Parse boolLib bossLib;\nval _ = new_theory "printed";\n'
            + eqs + "\nval _ = export_theory();\n", encoding="utf-8")
        shutil.copy(HERE / "sugar/utilsScript.sml", out)
        run(hol / "bin/Holmake", "utilsTheory.uo", cwd=out)
        print("HOL4 proved finite filter and restriction membership and unrestricted image membership.")
    if isabelle:
        if run("isabelle", "version", "-i", text=True).strip() != ISA_REV:
            raise ValueError("expected Isabelle2026")
        eqs = definitions("MachineDefUtils.thy", r"^definition {} +:: .*?(?=\n\n)", "restrict0")
        (out / "Printed.thy").write_text("theory Printed imports Main begin\n" + eqs + "\nend\n", encoding="utf-8")
        shutil.copy(HERE / "sugar/Utils.thy", out)
        (out / "ROOT").write_text("session LemPPCSets = HOL +\n  theories Utils\n", encoding="utf-8")
        run("isabelle", "build", "-o", "quick_and_dirty=false", "-o", "skip_proofs=false", "-D", out)
        print("Isabelle proved all three finite laws and empty filter and image results on infinite inputs.")


def check(work, remote, hol, isabelle):
    src = fetch(work, remote)
    libs, printed = reference(work, src)
    if hol or isabelle:
        native(work, hol, isabelle)
    spec = work / "profiles.lem"
    spec.write_text(printed, encoding="utf-8")
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Sugar.Examples.PPC.Thms",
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
