"""Adapt Neel Krishnaswami's SC marking and counting proofs at 710257e1."""

from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "liberal-join"))
import port
from port import DOC, POOL, cmds, path, proof, proof_name, render, statement, table, topic

BASE = port.PIN
PIN = "710257e12e8dac0ef061768bb347ce4983dafd56"
ROOT = "Silmaril.SSA.KrishnaswamiUnifCounting"
PROOFS = "Silmaril.Proofs.SSA.KrishnaswamiUnifCounting"
VERSION = "SSA.V710257e1"
PRIOR = port.ROOT + ".Thms"
HISTORY = [*port.HISTORY, DOC / "liberal-join-names.tsv"]


def history():
    return {s: (m, n, k) for p in HISTORY for line in p.read_text().splitlines()[1:]
            for m, s, n, k in [line.split("\t")]}


def fresh(stem, n):
    grouped = {
        "PoolLazyBack": {"LzBackT", "LzBack", "LzBack.iff", "Env.lazyOf", "Env.lazyOfMulAction",
                         "ShownAt", "BackInvAt", "BackInvOk", "BackStepOk", "BackMoveOk"},
        "PoolLazyBackAux": set(),
        "PoolLazyBackCase": {"LzBackT.reheap", "BackStepAt", "BackRestAt", "BackStayAt", "BackInvRestAt"},
        "PoolLazyBackLem": {"LzBack.heap_inl", "LzBack.intro_inl"},
        "PoolLazyBackHeap": {"back_heap_eq"},
        "PoolLazyBackBind": {"BackInv.bind_one", "LzBack.bind_one", "LzBack.bind", "BackInv.bind"},
        "PoolLazyBackShared": {"target_supports"},
        "PoolLazyProph": {"bk_tr_cases", "prAt_of_seq"},
        "PoolLazyPre": {"lazy_pre_step", "lazy_pre_move"},
    }
    if stem in grouped:
        return n in grouped[stem]
    return n not in {"Sys.Inf.bk", "LibOk"}


def imports(stem, src, inputs):
    if stem == "PoolLazyBack":
        return [PRIOR]
    deps = re.findall(r"^import SSA\.SC\.Thread\.(PoolLazy\w*)$", src, re.M)
    if "PoolLazyBackAux" in deps:
        deps.remove("PoolLazyBackAux")
        deps.extend(["PoolLazyBackHeap", "PoolLazyProph"])
    return [ROOT + "." + topic(k) + ".Thms" for k in deps if k in inputs]


def adapt(stem, n, text):
    text = text.replace("LzSt.mk.injEq", "_root_.SSA.V2a3fbcd1.SC.Pool.LzSt.mk.injEq")
    text = text.replace("private theorem BackInv.", "private theorem _root_.SSA.V6807f849.SC.Pool.BackInv.")
    for field in ("shWait", "bdWait"):
        text = text.replace(f"BackInv.{field} hI", f"_root_.SSA.V6807f849.SC.Pool.BackInv.{field} hI")
    for method in ["lazy", "rest"]:
        text = text.replace(f"(E.liberal M sem F).{method} M sem",
                            f"Env.{method} M sem (SSA.SC.Pool.Env.liberal M sem E F)")
    text = re.sub(r"\(sys M sem (L|\([^()]+\))\)\.live", r"(V6807f849.Sys.live (sys M sem \1))", text)
    text = text.replace("Sys.live_inf_", "V6807f849.Sys.live_inf_")
    # At the false marking both actions elaborate. Select the author's new one.
    if n in {"back_inf", "back_inf_of"}:
        text = text.replace("Known (Env.lazyOf M sem E G Rs fun _ => False)",
                            "@Known 𝔸 _ _ S W _ Fml _ Z _ _ _ (Env.lazyOf M sem E G Rs fun _ => False)\n"
                            "      (Env.lazyOfMulAction M sem E G Rs fun _ => False)")
    # Reduce the one concrete branch without regenerating either index
    # map's equations. Their original proof module already owns those.
    if n == "back_heap_eq":
        text = text.replace("simp [RIx.toL, LIx.toR, hc]",
                            "change (if b ∈ x.priv ∨ b ∈ σ.th.dom then RIx.tgt (.ent b) else RIx.ph b) = _\n"
                            "      rw [if_neg hc]")
    if stem == "PoolLazyBackRun":
        text = text.replace("hB.env_eq", "hB.proof_env_eq")
    if stem == "PoolLazyBackStart":
        text = text.replace("hS.target H", "hS.proof_target H")
    return port.adapt(stem, n, text)


def inventory(inputs):
    old = history()
    entries = []
    for stem, src in inputs.items():
        for full, kind, _, _, body in cmds(src):
            if kind.startswith("private "):
                continue
            if not fresh(stem, full.removeprefix(POOL)):
                entries.append((stem, full, old[full][1], kind))
                continue
            dest = VERSION + "." + full.removeprefix("SSA.")
            entries.append((stem, full, dest, kind))
            if kind == "structure":
                fields = [(k, "projection") for k in re.findall(r"^  ([\w']+) :", body, re.M)]
                fields += [("mk", "ctor"), ("rec", "rec")]
                fields += [(k, "helper") for k in ("casesOn", "recOn", "mk._flat_ctor")]
                entries += [(stem, full + "." + k, dest + "." + k, tag) for k, tag in fields]
    if len(entries) != len({row[1] for row in entries}):
        raise ValueError("Duplicate public name")
    return entries


def split(inputs):
    entries = inventory(inputs)
    # Earlier headers own the guarded observer, invariant and machine laws.
    # Re-export their names alongside this edition's relations and theorems.
    moved = {s for _, s, t, _ in entries if t.startswith(VERSION + ".")}
    links = port.earlier.exports((s, t) for s, (_, t, k) in history().items()
                                 if s not in moved and k not in {"helper", "projection", "rec", "derived"})
    unused = {}
    for line in Path(__file__).with_name("parameters.tsv").read_text().splitlines()[1:]:
        stem, name, omit, args = line.split("\t")
        unused[stem, name] = omit, args
    files = {}
    for stem, src in sorted(inputs.items()):
        if stem == "PoolLazyBackAux":
            continue
        scope = "SC.Pool"
        ns = VERSION + "." + scope
        defs, headers, bodies = [], [], []
        prev = {}
        for full, kind, ctx, mods, text in cmds(src):
            n = full.removeprefix("SSA." + scope + ".")
            if not kind.startswith("private ") and not fresh(stem, n):
                continue
            if kind == "theorem":
                text = re.sub(r"^theorem \S+", "theorem " + n, text, count=1)
                headers.append((ctx, "\n".join([*mods, adapt(stem, n, statement(text, n))])))
                prev[n] = proof_name(n)
            if kind == "theorem" or kind.startswith("private "):
                for before, after in prev.items():
                    text = re.sub(r"(?<![\w.])" + re.escape(before) + r"(?![\w'])", after, text)
                mods = [m for m in mods if not m.startswith("/--")]
                text = adapt(stem, n, text)
                bodies.append(proof(stem, n, ctx, mods, text, unused))
            else:
                defs.append((ctx, "\n".join([*mods, adapt(stem, n, text)])))

        def emit(mod, deps, items, *, exposed=False, imp=None, aliases=""):
            title = f"/- Neel Krishnaswami · ssa-v2 · {path(stem)}\n   Revision {PIN}. See NOTICES/KrishnaswamiSSA. -/"
            uses = ["public import " + d for d in deps] + (["import " + imp] if imp else [])
            parts = ["module", "\n".join(uses), title]
            if items or aliases:
                parts += [("@[expose] " if exposed else "") + "public section"]
                parts += ["universe u", "namespace " + ns, "open _root_.SSA.Pool Nom SepAlg\n"
                          "open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul "
                          "stripTok stripTok_empty stripTok_smul)\nopen scoped Pointwise ProdAlg"]
                if stem.startswith("PoolLazyBackInv") or stem == "PoolLazyBackShared":
                    parts += ["open _root_.SSA.SC.Pool (tk tk_join tk_hdl tk_cell tk_runTok tk_emp "
                              "tk_eq_of_snd tk_subset_left tk_subset_right tk_subset_supp tk_subset_supp_part)"]
                parts += [aliases, render(items)]
                parts += ["end " + ns]
            out = "\n\n".join(p for p in parts if p)
            files[Path(mod.replace(".", "/") + ".lean")] = ("\n".join(l.rstrip() for l in out.splitlines()) + "\n").encode()

        header, private = (r + "." + topic(stem) for r in (ROOT, PROOFS))
        deps = imports(stem, src, inputs)
        if defs:
            emit(header + ".Defs", deps, defs, exposed=True, aliases=links if stem == "PoolLazyBack" else "")
            deps = [header + ".Defs"]
        if bodies:
            emit(private, deps, bodies)
        emit(header + ".Thms", deps, headers, imp=private if bodies else None)
    if unused:
        raise ValueError(f"Unknown unused parameters: {list(unused)}")
    return files, table(entries)
