"""Check the acquire₁ switch in Neel Krishnaswami's ssa-v2.

Run with lake env python3 and a local Git checkout of the author source.
All reference builds are temporary. Neither checkout is modified.
"""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import csv
import hashlib
import io
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

BASE = "4a624ed5280b4ac5e75b33e45f8e074778a19d78"
PIN = "ff77e9047eafd3ef8dc127ac841d28152639861d"
DOCS = Path("docs/ssa/ssa-v2")
AUDIT = Path("tests/ssa/krishnaswami/Step2Audit.lean")


def table(filename):
    with (DOCS / filename).open(encoding="utf-8") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def sources(repo, pin):
    data = subprocess.check_output(["git", "--no-replace-objects", "-C", repo, "archive", pin, "lean"])
    with tarfile.open(fileobj=io.BytesIO(data)) as tree:
        return {
            path.name: tree.extractfile(path).read()
            for path in tree if path.isfile() and path.name.endswith(".lean")
        }


def module(path):
    return path.removeprefix("lean/").removesuffix(".lean").replace("/", ".")


def check_scripts(before, after):
    """Check also the six unchanged prerequisites with different elaborated proofs."""
    cases = {
        "Generic/Calculus/Conc/MetaSubst": ("CDerOn.substOK", [
            ("SSA.Ref.Tm.subst_lift_z", "Tm.subst_lift_z"),
            ("MSubst.liftC_val, Tm.subst_lift_z]", "Tm.subst_lift_z]"),
        ]),
        "Generic/Calculus/Conc/MetaFrame": ("CDerOn.frameOK", [("Designated.Ref.", "Ref.")]),
        "Generic/Calculus/Conc/MetaLawLeft": ("GenReg.observe_discard_aux", [
            ("MSubst.gone]", "MSubst.gone, MSubst.id_all]"), ("erw [LTyR", "rw [LTyR"),
        ]),
        "Generic/Calculus/Conc/MetaLaw": ("CLaw.substClosed", [
            ("SSA.Vff77e904.Ref.CLaw <;> first", "SSA.Ref.CLaw <;> first | assumption"),
        ]),
        "SC/Conc/EqPoolRunsLaw": ("poolRoLawsOrder", [
            ("SSA.Pool.", "Pool."), ("SSA.Ref.validRuns_any", "validRuns_any"),
        ]),
        "SC/Std/Le": ("choiceRules", [("Specified.Ref.Specs.FlipEmp.lift flipEmp", "flipEmp.lift")]),
    }

    def declaration(source, name):
        # All six have a theorem line at column zero and an indented proof.
        pattern = rf"^theorem {re.escape(name)} .*?(?=^\S|\Z)"
        match, = re.findall(pattern, source, re.M | re.S)
        return match

    for stem, (name, edits) in cases.items():
        path = f"lean/SSA/{stem}.lean"
        if before[path] != after[path]:
            raise ValueError(f"Cannot use script comparison for changed {path}")
        topic = stem.removeprefix("Generic/Calculus/").removeprefix("SC/")
        impl = Path(f"Silmaril/Proofs/SSA/KrishnaswamiStep2/{topic}.lean")
        source = impl.read_text(encoding="utf-8").replace("proof_", "").replace("CRuleD16", "CRule")
        script = declaration(source, name)
        for old, new in edits:
            if old not in script:
                raise ValueError(f"Unrecognized adaptation at {name}")
            script = script.replace(old, new)
        if script.split() != declaration(after[path].decode(), name).split():
            raise ValueError(f"Prerequisite proof script mismatch at {name}")


def compatibility():
    # The reference uses Lean 4.34. On the Silmaril toolchain, spell out
    # implicit arguments, delimit a singleton and mark noncomputable code.
    # The caller checks that no edited source module is part of the delta.
    return {
        "SSA.RA.Cons": [(693, "rSafeD_of_safeD", "rSafeD_of_safeD "
                         "(Q := Machine.framePostD Q (R.eraseP f)) "
                         "(Sp := Machine.frameStopD Sp (R.eraseP f))")],
        "SSA.RA.SafeNames": [(784, "h'.elim", "False.elim h'")],
        "SSA.RA.SafeXNames": [(256, "h'.elim", "False.elim h'")],
        "SSA.SC.Conc.EffOrderGen": [(200, "conseq p2", "conseq (Sp' := fun _ => ∅) p2")],
        "SSA.SC.Conc.LeTEqR": [(i, ".conseq ", ".conseq (Q' := fun _ => Set.univ) ")
                                for i in [51, 52]],
        "SSA.SC.Std.MetaAx": [(35, "{Heap.single", "{(Heap.single"), (36, "))} : Set", ")))} : Set")],
        "SSA.SC.Std.Specs": [(368, "def pt", "noncomputable def pt")],
        "SSA.SC.Thread.PiSafeForget": [(431, "h'.elim", "False.elim h'")],
        "SSA.SC.Thread.SafeDNames": [(492, "(Q' :=", "(Q := fun _ => ∅) (Q' :=")],
        "SSA.SC.Thread.SafeDTotNames": [(472, "(Q' :=", "(Q := namesPostT fun _ => ∅) "
                                         "(Sp := namesStopT fun O => {q | q ∈ sem Qf ∧ (tot → O = ∅)}) "
                                         "(Q' :=")],
    }


def prepare(repo, folder):
    before, after = sources(repo, BASE), sources(repo, PIN)
    delta = table("delta-step2.tsv")
    paths = {p for p in before.keys() | after.keys() if before.get(p) != after.get(p)}
    if paths != {r["source_path"] for r in delta} or len(paths) != len(delta):
        raise ValueError("Incorrect source inventory")
    for row in delta:
        path = row["source_path"]
        if hashlib.sha256(after[path]).hexdigest() != row["sha256_at_ff77e904"]:
            raise ValueError(f"Source digest mismatch at {path}")
    check_scripts(before, after)
    changed = set(map(module, paths))
    roots = changed | {r["source_module"] for r in table("switch-names.tsv")}
    patches = compatibility()
    if changed & patches.keys():
        raise ValueError("The delta must be compiled verbatim")
    graph = {}
    queue = list(roots)
    while queue:
        name = queue.pop()
        if name in graph:
            continue
        path = name.replace(".", "/") + ".lean"
        deps = []
        for rev, tree in [("after", after), ("before", before)]:
            lines = tree["lean/" + path].decode().splitlines(keepends=True)
            for i, old, new in patches.get(name, []):
                if lines[i - 1].count(old) != 1:
                    raise ValueError(f"Unrecognized reference source at {name}:{i}")
                lines[i - 1] = lines[i - 1].replace(old, new)
            source = "".join(lines)
            dest = folder / rev / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(source, encoding="utf-8")
            deps.append(set(re.findall(r"^import (SSA\.[\w.]+)", source, re.M)))
        if deps[0] != deps[1]:
            raise ValueError(f"Imports differ at {name}")
        graph[name] = deps[0]
        queue.extend(deps[0])
    (folder / "roots").write_text("\n".join(sorted(roots)), encoding="utf-8")
    return graph, changed


def build(folder, graph, changed, jobs):
    def compile_one(name, recompile):
        path = Path(name.replace(".", "/") + ".lean")
        obj = path.with_suffix(".olean")
        for rev in ["after", "before"]:
            base = folder / rev
            if rev == "before" and not recompile:
                os.link(folder / "after" / obj, base / obj)
                continue
            env = dict(os.environ, LEAN_PATH=str(base) + os.pathsep + os.environ["LEAN_PATH"])
            proc = subprocess.run(
                ["lean", "-j2", "-DautoImplicit=false", "-o", str(obj), str(path)],
                cwd=base, env=env, capture_output=True, text=True,
            )
            if proc.returncode:
                raise RuntimeError(f"{rev} {name}\n{proc.stdout}\n{proc.stderr}")

    # Reuse an olean only when its source and its entire import closure agree.
    waiting, done, pending = set(graph), set(), {}
    rebuild = set(changed)
    with ThreadPoolExecutor(jobs) as pool:
        while waiting or pending:
            for name in sorted(waiting):
                if len(pending) == jobs:
                    break
                if graph[name] <= done:
                    if graph[name] & rebuild:
                        rebuild.add(name)
                    pending[pool.submit(compile_one, name, name in rebuild)] = name
                    waiting.remove(name)
            if not pending:
                raise ValueError("Cyclic reference imports")
            for future in wait(pending, return_when=FIRST_COMPLETED).done:
                future.result()
                done.add(pending.pop(future))
    print(f"Compiled {len(done)} modules, including {len(rebuild)} at both pins.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        graph, changed = prepare(args.checkout, folder)
        build(folder, graph, changed, args.jobs)
        subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true",
                        "--run", str(AUDIT), tmp], check=True)


if __name__ == "__main__":
    main()
