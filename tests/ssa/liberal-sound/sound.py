"""Split Neel Krishnaswami's SC liberal soundness and forward modules at e4af7af9."""

from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "unif-forward"))
import forward
from forward import DOC, POOL, cmds, path, proof, proof_name, render, statement, table, topic

BASE = forward.PIN
NOTES = "c16b8bf01ff6547512d0e49a678308e67fc9fd44"
PIN = "e4af7af9c2c80e8a1127c424e6398732ed3f78bd"
PINS = (BASE, NOTES, PIN)
VERSION = "SSA.Ve4af7af9"
ROOT = "Silmaril.SSA.KrishnaswamiLiberalSound"
PROOFS = "Silmaril.Proofs.SSA.KrishnaswamiLiberalSound"
HISTORY = [*forward.HISTORY, DOC / "unif-forward-names.tsv"]
FWD = "PoolLazyFwd"
SOUND = "PoolLiberalSound"
SHARED = forward.SHARED | {"LibSt.noFree", "LzSt.noFree"}
JOIN = forward.counting.port.ROOT
DEPS = {
    FWD: [forward.ROOT + ".Thread.PoolLazyFwd.Thms"],
    FWD + "Start": [ROOT + ".Thread.PoolLazyFwd.Thms"],
    SOUND + "A": [JOIN + ".Thread.PoolLiberalJoinOk.Thms",
                  JOIN + ".Thread.PoolLazyBackShared.Thms",
                  "Silmaril.SSA.KrishnaswamiTokNamed.Thread.PoolTokNamed.Thms",
                  JOIN + ".Run.SysLive.Thms"],
    **{SOUND + k: [ROOT + ".Thread." + SOUND + prev + ".Thms"]
       for k, prev in zip(("B", "C", "D", ""), "ABCD")},
}


def merge_methods(text):
    """Qualify chained uses of the new methods on the earlier MgRel type."""
    keys = "setThrR|dropThrR|setTokR|dropTokR|putOutR|dropOutR|setRestR|withTblR|withTblL"
    text = re.sub(r"\bhR\.(" + keys + r")\b", r"MgRel.\1 hR", text)
    while m := re.search(r"\)\.(" + keys + r")\b", text):
        depth = 1
        i = m.start()
        while depth:
            i -= 1
            depth += (text[i] == ")") - (text[i] == "(")
        text = text[:i] + "MgRel." + m[1] + " " + text[i:m.start() + 1] + text[m.end():]
    return text


def adapt(stem, text):
    if stem.startswith(FWD):
        return forward.adapt(text)
    text = text.replace("h.agree.of_snd", "Tbl.Agree.of_snd h.agree")
    text = text.replace("h1.tokRel_plain", "TAct.tokRel_plain h1")
    text = re.sub(r"\(sys M sem (E|\(E.liberal M sem F\))\).live", r"(V6807f849.Sys.live (sys M sem \1))", text)
    if stem in {SOUND + "C", SOUND + "D", SOUND}:
        owner = "" if stem == SOUND + "D" else " (o := o)"
        for src, tgt in [
            ("hb.mg.spl", "LibMg.spl hb.mg"), ("hb.whole", "LibJoin.whole hb"),
            ("hb.mg.mgRel", f"(LibMg.mgRel{owner} hb.mg)"), ("h1.dom_sub", "TAct.dom_sub h1"),
            ("hT.ent_or", "TAct.ent_or hT"), ("hact.ent_or", "TAct.ent_or hact"),
            ("hT'.mg ", "TAct.mg hT' "), ("h.ctx hN", "LibJoinF.ctx hN h"),
            ("hFm.reenv", "FitsAt.reenv hFm"), ("hact.dom_sub", "(EAct.dom_sub hact)"),
            ("hst.carryMgR", "Step.carryMgR hst"), ("hstm.runs", "Step.runs hstm"),
            ("hst.learnt hI", "Step.learnt hI hst"), ("hst.tok_dom", "(Step.tok_dom hst)"),
            ("hst.mergeLib hW hM", "BStep.mergeLib hW hM hst"),
            ("hst.tbl_eq", "BStep.tbl_eq hst"), ("hst.ids_sub", "BStep.ids_sub hst"),
        ]:
            text = text.replace(src, tgt)
        text = merge_methods(text)
    text = text.replace("hr.of_live", "(V6807f849.Sys.Reach.of_live hr)")
    text = text.replace("hu.live", "V6807f849.Sys.Reach.live hu")
    if stem == SOUND + "D":
        text = text.replace("h.lift ", "TAct.lift h ").replace("h.val_ne ", "TAct.val_ne h ")
        text = text.replace("hact.mgIn", "TAct.mgIn hact")
        text = text.replace("hR.tbl.thInsIn", "TblMg.thInsIn hR.tbl")
        text = text.replace("l₀.ent", "Lbl.ent l₀")
        text = text.replace("hst.doms", "Step.doms hst")
    if stem == SOUND:
        text = text.replace("hst.carryMg ", "Step.carryMg hst ").replace("hst.doms", "Step.doms hst")
        text = text.replace("hsm.runs", "Step.runs hsm")
        text = text.replace("[liberal_part_start]", "[SSA.SC.Pool.liberal_part_start]")
    return text


def inventory(inputs):
    for stem, src, target, kind in forward.inventory(inputs):
        old = stem == FWD and any(src == POOL + k or src.startswith(POOL + k + ".") for k in SHARED)
        yield stem, src, target if old else target.replace(forward.VERSION, VERSION), kind


def split(inputs, original):
    def common(src):
        return {n: (k, ctx, text) for n, k, ctx, _, text in cmds(src) if n.removeprefix(POOL) in SHARED}

    if common(original) != common(inputs[FWD]) or len(common(original)) != len(SHARED):
        raise ValueError("Different shared forward declarations")
    files = {}
    # Keep every unused section parameter in the proof type, just as in
    # the public header. Use explicit binders instead of linter switches.
    explicit = {"stripTok_fst'", "Tbl.Agree.of_snd", "Cfg.whole_snd", "EAct.fitsAt_runs",
                "FitsAt.reenv", "Cfg.prod_env_join", "stripTok_run_mem", "Cfg.whole_snd_setThr"}
    unused = {(k, n.removeprefix(POOL)): ("explicit", "-") for k, src in inputs.items()
              for n, *_ in cmds(src) if n.removeprefix(POOL) in explicit or
              n.startswith((POOL + "MgRel.", POOL + "TblMg."))}
    unused[SOUND, "libJoinF_step"] = ("-", "hM hL hTok")
    unused[SOUND, "libJoinF_move"] = ("-", "hL")
    for stem, src in sorted(inputs.items()):
        defs, headers, bodies = [], [], []
        prev = {}
        for full, kind, ctx, mods, text in cmds(src):
            n = full.removeprefix(POOL)
            if stem == FWD and n in SHARED:
                continue
            if n == "FwdStartOk":
                mods = [m.replace("A proposition: it is not proved.",
                                  "For the proof see `fwdStartOk` in `PoolLazyFwdStart`.") for m in mods]
            if kind != "theorem":
                defs.append((ctx, "\n".join([*mods, adapt(stem, text)])))
                continue
            text = re.sub(r"^theorem \S+", "theorem " + n, text, count=1)
            headers.append((ctx, "\n".join([*mods, adapt(stem, statement(text, n))])))
            prev[n] = proof_name(n)
            text = adapt(stem, text)
            for before, after in prev.items():
                text = re.sub(r"(?<![\w.])" + re.escape(before) + r"(?![\w'])", after, text)
            mods = [m for m in mods if not m.startswith("/--")]
            bodies.append(proof(stem, n, ctx, mods, text, unused))

        def emit(mod, deps, items, *, exposed=False, imp=None):
            title = f"/- Neel Krishnaswami · ssa-v2 · {path(stem)}\n   Revision {PIN}. See NOTICES/KrishnaswamiSSA. -/"
            uses = ["public import " + d for d in deps] + (["import " + imp] if imp else [])
            parts = ["module", "\n".join(uses), title]
            if items:
                ns = VERSION + ".SC.Pool"
                opens = ["open _root_.SSA.Pool Nom SepAlg",
                         "open _root_.SSA.SC.Pool (LibSt LbThr stripTok markHeld stripTok_smul stripTok_empty markHeld_empty)"]
                if stem.startswith(FWD):
                    opens += ["open _root_.SSA.V710257e1.SC.Pool",
                              "open _root_.SSA.Vc314fd3e.SC.Pool"]
                else:
                    opens.append("open _root_.SSA.V6807f849.SC.Pool")
                parts += [("@[expose] " if exposed else "") + "public section",
                          "universe u", "namespace " + ns, "\n".join([*opens, "open scoped Pointwise ProdAlg"]),
                          render(items)]
                if exposed and stem == FWD:
                    parts.append("-- Generate the match equations in the module that owns the definitions.\n"
                                 "attribute [local simp] slotTblEnv TakesOut")
                parts.append("end " + ns)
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
