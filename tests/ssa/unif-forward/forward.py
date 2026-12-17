"""Adapt Neel Krishnaswami's six new SC topics through c314fd3e."""

from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "unif-counting"))
import counting
from counting import DOC, POOL, path, proof, proof_name, render, statement, table, topic

BASE = counting.PIN
MID = "5da8f37b4476efb6f8698b5d7f752c82c8b15273"
NOTE = "881d8dc1d7208e4164854152986eaf3fd746c6de"
PIN = "c314fd3e43d75001809225c02af0b151f555c373"
ROOT = "Silmaril.SSA.KrishnaswamiUnifForward"
PROOFS = "Silmaril.Proofs.SSA.KrishnaswamiUnifForward"
VERSION = "SSA.Vc314fd3e"
HISTORY = [*counting.HISTORY, DOC / "unif-counting-names.tsv"]
DEPS = {
    "PoolLazyBackReach": [counting.ROOT + ".Thread.PoolLazyBackOk.Thms"],
    "PoolLazyFwd": [counting.ROOT + ".Thread.PoolLazyPreStart.Thms",
                    "Silmaril.SSA.Krishnaswami.Thread.PoolResume.Thms"],
    "PoolLazyFwdStart": [ROOT + ".Thread.PoolLazyFwd.Thms"],
    "PoolLazyPreKeep": [counting.ROOT + ".Thread.PoolLazyPreStart.Thms"],
    "PoolSidesPE": [counting.ROOT + ".Thread.PoolLazyBack.Thms",
                    "Silmaril.SSA.KrishnaswamiUnifPrefix.Thread.PoolUnifPrefix.Thms"],
    "PoolTight": ["Silmaril.SSA.Krishnaswami.Thread.PoolForget.Thms",
                  "Silmaril.SSA.KrishnaswamiLiberalJoin.Run.SysLive.Thms"],
}


def cmds(src):
    for full, *args in counting.cmds(src):
        yield full.removeprefix(POOL + "_root_."), *args


def adapt(text):
    # The versioned extensions live outside the namespace of their argument type.
    text = text.replace("E.tight", "(Env.tight E)").replace("hN.tight", "(Env.Named.proof_tight hN)")
    text = text.replace("hK.env.tight", "Env.Named.proof_tight hK.env")
    for k in ("U", "V", "(sys M sem E)", "(sys M sem (Env.tight E))"):
        text = text.replace(k + ".live", "(SSA.V6807f849.Sys.live " + k + ")")
    text = text.replace("(proof_tight_back_sim hW hE hsem hK.env).live",
                        "(SSA.Vc314fd3e.Sys.Sim.proof_live (proof_tight_back_sim hW hE hsem hK.env))")
    for obj, kind in [("x.env", "LibSt"), ("o", "LibSt"), ("x", "LzSt")]:
        text = text.replace(obj + ".noFree", f"({kind}.noFree {obj})")
    text = text.replace("hP.names", "(PreStart.names hP)")
    text = text.replace("ha.dom_sub", "TAct.dom_sub ha").replace("hs.learnt hI", "Step.learnt hI hs")
    for h in ("hs", "hst"):
        text = text.replace(h + ".doms", f"Step.doms {h}")
    return text.replace("BackInv.bdWait hI", "_root_.SSA.V6807f849.SC.Pool.BackInv.bdWait hI")


def inventory(inputs):
    entries = []
    for stem, src in inputs.items():
        for n, kind, _, _, body in cmds(src):
            if kind.startswith("private "):
                continue
            p = n.replace("SSA.", VERSION + ".", 1)
            entries.append((stem, n, p, kind))
            if kind == "structure":
                fields = [(k, "projection") for k in re.findall(r"^  ([\w']+) :", body, re.M)]
                fields += [("mk", "ctor"), ("rec", "rec")]
                fields += [(k, "helper") for k in ("casesOn", "recOn", "mk._flat_ctor")]
                entries += [(stem, n + "." + k, p + "." + k, tag) for k, tag in fields]
    return entries


def split(inputs):
    unused = {}
    for line in Path(__file__).with_name("parameters.tsv").read_text().splitlines()[1:]:
        stem, name, omit, args = line.split("\t")
        unused[stem, name] = omit, args
    files = {}
    for stem, src in sorted(inputs.items()):
        defs, headers, bodies = [], [], []
        prev = {}
        for full, kind, ctx, mods, text in cmds(src):
            n = full.removeprefix(POOL)
            if n == "FwdStartOk":
                # The later file of the same edition proves this particular obligation.
                mods = [m.replace("A proposition: it is not proved.",
                                  "For the proof see `fwdStartOk` in `PoolLazyFwdStart`.")
                        for m in mods]
            if n == "SSA.Sys.Sim.live":
                n = "_root_." + VERSION + ".Sys.Sim.live"
            if kind == "theorem":
                text = re.sub(r"^theorem \S+", "theorem " + n, text, count=1)
                headers.append((ctx, "\n".join([*mods, adapt(statement(text, n))])))
                prev[n] = proof_name(n)
            if kind == "theorem" or kind.startswith("private "):
                for before, after in prev.items():
                    text = re.sub(r"(?<![\w.])" + re.escape(before) + r"(?![\w'])", after, text)
                mods = [m for m in mods if not m.startswith("/--")]
                bodies.append(proof(stem, n, ctx, mods, adapt(text), unused))
            else:
                defs.append((ctx, "\n".join([*mods, adapt(text)])))

        def emit(mod, deps, items, *, exposed=False, imp=None):
            title = f"/- Neel Krishnaswami · ssa-v2 · {path(stem)}\n   Revision {PIN}. See NOTICES/KrishnaswamiSSA. -/"
            uses = ["public import " + d for d in deps] + (["import " + imp] if imp else [])
            parts = ["module", "\n".join(uses), title]
            if items:
                ns = VERSION + ".SC.Pool"
                parts += [("@[expose] " if exposed else "") + "public section",
                          "universe u", "namespace " + ns]
                opens = ["open _root_.SSA.Pool Nom SepAlg"]
                if stem != "PoolTight":
                    opens += ["open _root_.SSA.SC.Pool (LibSt LbThr stripTok markHeld stripTok_smul stripTok_empty markHeld_empty)",
                              "open _root_.SSA.V710257e1.SC.Pool"]
                parts += ["\n".join([*opens, "open scoped Pointwise ProdAlg"]), render(items), "end " + ns]
            text = "\n\n".join(parts)
            files[Path(mod.replace(".", "/") + ".lean")] = ("\n".join(l.rstrip() for l in text.splitlines()) + "\n").encode()

        header, private = (r + "." + topic(stem) for r in (ROOT, PROOFS))
        deps = DEPS[stem]
        if defs:
            emit(header + ".Defs", deps, defs, exposed=True)
            deps = [header + ".Defs"]
        if bodies:
            emit(private, deps, bodies)
        emit(header + ".Thms", deps, headers, imp=private if bodies else None)
    if unused:
        raise ValueError(f"Unused parameter corrections: {list(unused)}")
    return files, table(inventory(inputs))
