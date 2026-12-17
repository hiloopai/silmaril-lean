"""Compare Neel Krishnaswami's selectable effect rule and two closed endpoints.

Run with lake env python3 and a local checkout of the three source pins.
The comparison builds temporary reference modules without editing either checkout.
"""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_step2 import build, compatibility, module, sources, table

BASE = "2cf150eaba886f3be0bd3ebb420418dd3dac3aef"
PIN = "a743ddf418004dd17b504a146be59e99a84b64d5"
ENDS = "48b69ab84aa82be441c36f6c24e1a5456d05460a"
AUDIT = Path("tests/ssa/krishnaswami/EqEffectAudit.lean")


def check_scripts(after):
    """Compare the tactics for the six independently rechecked source witnesses."""
    cases = {
        "substOK": "Subst", "frameOK": "Frame", "stoupOK": "Stoup", "simAtOK": "SimAt",
        "prod_eta_conv": "EtaVal", "sum_eta": "EtaVal",
    }

    def body(text, name):
        text = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
        pattern = rf"^theorem CDerOn\.{name} .*?:= by\n(.*?)(?=^\S|\Z)"
        proof, = re.findall(pattern, text, flags=re.M | re.S)
        return " ".join(proof.split())

    for name, stem in cases.items():
        topic = f"Generic/Calculus/Conc/Meta{stem}.lean"
        path = Path("Silmaril/Proofs/SSA/KrishnaswamiEqEffect") / topic
        expected = body(after["lean/SSA/" + topic].decode(), name)
        actual = body(path.read_text(encoding="utf-8"), "proof_" + name)
        actual = actual.replace("CRuleD16", "CRule")
        actual = actual.replace(".proof_", ".")
        if name == "simAtOK":
            actual = actual.replace("Designated.Ref.obsA", "obsA").replace("Specified.Ref.CAssn.", "CAssn.")
        actual = actual.replace("Designated.Ref.", "Ref.")
        actual = actual.replace("_root_.SSA.Ref.Tm.subst_lift_z", "Tm.subst_lift_z")
        actual = actual.replace("MSubst.liftC_val, Tm.subst_lift_z]", "Tm.subst_lift_z]")
        if name == "prod_eta_conv":
            actual = actual.replace(
                "simp only [MSubst.comp_all, MSubst.one, MSubst.consC_all, MSubst.id_all] ", "")
            actual = actual.replace("I.substEnv_cons, I.substEnv_id]",
                                    "I.substEnv_cons, MSubst.id_all, I.substEnv_id]")
        if name == "sum_eta":
            actual = actual.replace("erw [Interpretation.", "rw [Interpretation.")
            actual = actual.replace("MSubst.id_all, I.substEnv_id, hw']",
                                    "MSubst.id_all, MSubst.wkG_all, I.substEnv_wk, I.substEnv_id, hw']")
        if actual != expected:
            raise ValueError(f"Different proof script for {name}")


def prepare(repo, folder):
    before, after = sources(repo, BASE), sources(repo, PIN)
    delta = table("delta-eq-effect.tsv")
    paths = {p for p in before.keys() | after.keys() if before.get(p) != after.get(p)}
    if paths != {r["source_path"] for r in delta} or len(paths) != len(delta):
        raise ValueError("Incorrect source inventory")
    for row in delta:
        path = row["source_path"]
        if hashlib.sha256(after[path]).hexdigest() != row["sha256_at_a743ddf4"]:
            raise ValueError(f"Source digest mismatch at {path}")
    check_scripts(after)
    changed = set(map(module, paths))
    roots = changed | {"SSA.SC.Std.ClosedBelow", "SSA.SC.Std.TotCl"} | {r["source_module"] for r in table("switch-names.tsv")}
    roots.update({
        "SSA.Generic.Calculus.Conc.CtxTy",
        "SSA.Generic.Calculus.Conc.Embed",
        "SSA.Generic.Calculus.Conc.MetaDerived",
        "SSA.Generic.Calculus.Conc.MetaEtaLab",
        "SSA.Generic.Calculus.Conc.MetaFix",
        "SSA.Generic.Calculus.Conc.MetaLaw",
        "SSA.SC.Conc.MetaStd",
        "SSA.SC.Std.Ctx",
        "SSA.SC.Std.EffOrderForkRuns",
        "SSA.SC.Std.MetaAx",
        "SSA.SC.Std.TotBelow",
    })
    patches = compatibility()
    patches["SSA.RA.Atomic.StageOps"] = [(300, "def ", "noncomputable def ")]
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


def build_ends(repo, folder):
    before, after = sources(repo, PIN), sources(repo, ENDS)
    rows = table("delta-no-unif-ends.tsv")
    paths = {p for p in before.keys() | after.keys() if before.get(p) != after.get(p)}
    if paths != {r["source_path"] for r in rows} or len(rows) != 2:
        raise ValueError("Incorrect endpoint inventory")
    for row in rows:
        p = row["source_path"]
        if hashlib.sha256(after[p]).hexdigest() != row["sha256_at_48b69ab8"]:
            raise ValueError(f"Endpoint digest mismatch at {p}")
        dest = folder / "ends" / p.removeprefix("lean/")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(after[p])
        env = dict(os.environ, LEAN_PATH=str(folder / "after") + os.pathsep + os.environ["LEAN_PATH"])
        subprocess.run(["lean", "-DautoImplicit=false", "-o", str(dest.with_suffix(".olean")),
                        str(dest)], cwd=folder / "ends", env=env, check=True, capture_output=True)

    # Lean resolves the first matching package directory. Supply the
    # identical imports in that directory for the two independent leaves.
    for src in (folder / "after").rglob("*.olean"):
        dest = folder / "ends" / src.relative_to(folder / "after")
        if not dest.exists():
            dest.parent.mkdir(parents=True, exist_ok=True)
            os.link(src, dest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        graph, changed = prepare(args.checkout, folder)
        build(folder, graph, changed, args.jobs)
        build_ends(args.checkout, folder)
        driver = folder / "compare"
        subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true",
                        "-c", str(driver) + ".c", str(AUDIT)], check=True)
        subprocess.run(["leanc", "-O2", "-o", str(driver), str(driver) + ".c"], check=True)
        subprocess.run([str(driver), tmp], check=True)
        subprocess.run([str(driver), "ends", tmp], check=True)


if __name__ == "__main__":
    main()
