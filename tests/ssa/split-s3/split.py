"""Adapt the standalone part of Neel Krishnaswami's f590ad4c S3 split."""

from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "free-shown"))
import check_source as prior
from shown import POOL, adapt, cmds, proof, proof_name, render, statement

PIN = "f590ad4c25f3d06f230ba6003979ce238038d957"
BASE = "3d458426bf8193e9c250397f91c85c21fafa2091"
NS = "SSA.Vf590ad4c.SC.Pool"
API = "Silmaril.SSA.KrishnaswamiSplitS3"
BODIES = "Silmaril.Proofs.SSA.KrishnaswamiSplitS3"
MAP = HERE / "f590ad4c.tsv"
INPUTS = HERE / "inputs.tsv"
STEMS = tuple("PoolLazy" + x for x in
              ("Fwd", "FwdPriv", "FwdStart", "FwdThr", "FwdThrJoinA", "FwdThrLem", "FwdW", "S4"))

# Replace status notes about other files with descriptions of these statements.
DOCS = {
    "FwdAtW": "Forward relation before requiring a reason to retain every free lock copy.",
    "FwdAt": "The eager relation adds the free-copy condition to `FwdAtW`.",
    "FwdAt.coeW": "Forget the free-copy condition.",
    "FwdBindOk": "Obligation at a label. The surviving predictions obey a one-way inclusion.",
    "FwdFlushOk": "Obligation to reach the eager relation by zero or more unmarked moves.",
    "FwdMoveTo": "One move with the given mark, an unmarked tail and a strong target.",
    "FwdMoveToW": "One move with the given mark, an unmarked tail and a weak target.",
    "FwdMoveOk": "Forward move obligation with the copy, payload and private-stop guards.",
    "FwdMoveThrOk": "Thread move obligation. A renamed stopping thread must be private.",
    "FwdMoveEnvOk": "Forward obligation for a move of the underlying liberal environment.",
    "FwdMoveContOk": "Forward obligation when the rest continues from a result.",
    "FwdStepOk": "Guarded step of the real pool matched by one lazy pool step.",
    "FwdStartOk": "Entry condition for the two pools with an empty rest.",
    "FwdRunOk": "Whole-stage obligation under the transition, uniformity and result hypotheses.",
    "FwdThrAtOk": "Thread move obligation restricted to real labels satisfying `P`.",
    "FtjAt": "Join obligation restricted by the predicate on the name and part.",
    "FtjPrivOk": "The own table contains the thread at a private name.",
    "FtjCopyOk": "The own table contains the thread outside `priv`, excluded by `thPriv`.",
    "FtjOutOk": "No own-table entry and no predicted name in the renamed part.",
    "FtjBindOk": "No own-table entry and a predicted name in the renamed part.",
}
for case, label in zip(("Base", "Fork", "Newlock", "Stop", "Join", "Detach", "Acquire", "Release", "Destroy"),
                       ("quiet", "fork", "newlock", "stop", "join", "detach", "acquire", "release", "destroy")):
    DOCS["FwdThr" + case + "Ok"] = "The `" + label + "` case of the guarded thread move."


def dependency(stem):
    if stem == "PoolLazyFwd":
        return [prior.ROOT + ".Thread.PoolLazyFwd.Thms"]
    if stem == "PoolLazyFwdThrJoinA":
        return [API + ".Thread.PoolLazyFwdThr.Thms"]
    deps = [API + ".Thread.PoolLazyFwd.Thms"]
    if stem == "PoolLazyS4":
        deps.append("Silmaril.SSA.KrishnaswamiForwardS4.Thread.PoolLazyS4.Thms")
    return deps


def split(inputs):
    names = dict(prior.rows(MAP))
    seen = set()
    files = {}
    for stem in STEMS:
        headers, bodies, defs = [], [], []
        for key, kind, ctx, mods, text in cmds(inputs[stem]):
            if key not in names:
                continue
            n = key.removeprefix(POOL)
            prior.require(key not in seen and names[key] == NS + "." + n, "Wrong owner for " + key)
            seen.add(key)
            text = re.sub(r"^" + kind + r" \S+", kind + " " + n, text, count=1)
            text = adapt(stem, n, text)
            if kind == "theorem":
                headers.append((ctx, "\n".join([*mods, statement(text, n)])))
                text = text.replace("theorem " + n, "theorem " + proof_name(n), 1)
                text = text.replace("h.restPool", "h.proof_restPool")
                if n == "fwdStartOk":
                    # Lean 4.34 reduces these empty maps. Retain the same theorem dependencies.
                    text = text.replace("FMap.val_empty", "FMap.empty").replace("FMap.dom_empty", "FMap.empty")
                    text = text.replace("simp [LzSt.start, Tbl.nil] at h", "simp [LzSt.start, Tbl.nil, FMap.empty] at h")
                    text = text.replace("simp [Cfg.slots, Tbl.nil]", "simp [Cfg.slots, Tbl.nil, FMap.empty]")
                bodies.append(proof(stem, n, ctx, [m for m in mods if not m.startswith("/--")], text, {}))
            else:
                prior.require(all(m.startswith("/--") for m in mods), "Unexpected modifier on " + n)
                defs.append((ctx, "/-- " + DOCS[n] + " -/\n" + text))

        def emit(name, deps, items, impl=None, expose=False):
            imports = ["public import " + d for d in deps]
            if impl:
                imports.append("import " + impl)
            origin = (f"/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/{stem}.lean\n"
                      f"   Revision {PIN}. See NOTICES/KrishnaswamiSSA. -/")
            parts = ["module", "\n".join(imports), origin]
            if items:
                opens = ("universe u\nnamespace " + NS + "\nopen _root_.SSA.Pool Nom SepAlg\n"
                         "open _root_.SSA.SC.Pool (LibSt)\nopen _root_.SSA.Ve2a996fe.SC.Pool\n"
                         "open scoped Pointwise ProdAlg")
                if stem == "PoolLazyS4":
                    opens += ("\nopen _root_.SSA.V79f482db.SC.Pool (GivenChainOk StageOk)"
                              "\nopen _root_.SSA.Vc314fd3e.SC.Pool (PEHyp)")
                parts += [("@[expose] " if expose else "") + "public section",
                          opens, render(items), "end " + NS]
            path = Path(name.replace(".", "/") + ".lean")
            files[path] = ("\n\n".join(parts).rstrip() + "\n").encode()
        api = API + ".Thread." + stem
        impl = BODIES + ".Thread." + stem
        deps = dependency(stem)
        if defs:
            emit(api + ".Defs", deps, defs, expose=True)
            deps = [api + ".Defs"]
        if bodies:
            emit(impl, deps, bodies)
        emit(api + ".Thms", deps, headers, impl if bodies else None)
    prior.require(seen == set(names) and len(seen) == 38, "Incomplete split")
    return files
