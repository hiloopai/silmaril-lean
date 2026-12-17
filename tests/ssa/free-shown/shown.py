"""Split the declarations affected by Neel Krishnaswami's e2a996fe observation."""

from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "unif-forward"))
sys.path.insert(0, str(HERE.parent / "forward-guard"))
import forward
from forward import cmds, counting, proof, proof_name, render, statement
from generate import POOL, exports

PIN = "e2a996fe3f3f08d3454da360d261b7ca5561746a"
BASE = "4e6bef02fc7818ad1ba39a0316a1411f8fb6bed8"
ROOT = "Silmaril.SSA.KrishnaswamiFreeShown"
PROOFS = "Silmaril.Proofs.SSA.KrishnaswamiFreeShown"
NS = "SSA.Ve2a996fe.SC.Pool"
LEAF = """export _root_.SSA.V2a3fbcd1.SC.Pool (LzSt OwnKind LzBd LzPub)
namespace LzSt
export _root_.SSA.V2a3fbcd1.SC.Pool.LzSt (start smul_def supports_iff)
end LzSt"""
LEAF_NAMES = "LzSt OwnKind LzBd LzPub LzSt.start LzSt.smul_def LzSt.supports_iff".split()


def observe(src):
    """Use the versioned function. Dot notation on the original state selects the old one."""
    for m in reversed(list(re.finditer(r"\.shown(?![\w'])", src))):
        j = k = m.start()
        if src[k - 1] == ")":
            k -= 1
            depth = 1
            while depth:
                k -= 1
                depth += (src[k] == ")") - (src[k] == "(")
        else:
            while k and (src[k - 1].isalnum() or src[k - 1] in "._'"):
                k -= 1
        name = src[k:j]
        if name == "LzSt":
            continue
        if not name:
            raise ValueError("Missing observation argument")
        src = src[:k] + "(LzSt.shown " + name + ")" + src[m.end():]
    return src


def adapt(stem, n, text):
    if stem.startswith("PoolLazyFwdCont"):
        from guard import adapt as cont_adapt
        text = cont_adapt(text)
        for name in ["RoundPool.drop", "LzSt.supports_noFree"]:
            text = text.replace(name, "_root_.SSA.V4e6bef02.SC.Pool." + name)
    elif stem.startswith(("PoolLazyFwd", "PoolLazyS4")) or stem == "PoolLazyPreKeep":
        text = forward.adapt(text)
    else:
        text = counting.adapt(stem, n, text)
    text = text.replace("_root_.SSA.V6807f849.SC.Pool.BackInv.", "BackInv.")
    text = text.replace("x'.noFree", "(LzSt.noFree x')")
    text = text.replace("hB.proof_env_eq", "LzBackT.env_eq hB")
    if stem == "PoolLazyBackHeap":
        # The historical index maps already own their match equations.
        text = re.sub(r"(simp(?: only)?) \[((?:[LR]Ix\.to[LR], )+)",
                      lambda m: "delta " + m[2].replace(", ", " ").rstrip() +
                      "; " + m[1] + " [", text)
    if stem == "PoolLazyPreKeep":
        text = text.replace("by simp [MvLbl.names]", "by delta MvLbl.names; simp")
        text = text.replace("by simp [MvLbl.made]", "by delta MvLbl.made; simp")
        text = text.replace("simp_all [Lbl.adj, Lbl.made, ", "delta Lbl.adj Lbl.made at * <;> simp_all [")
    text = observe(text)
    if n == "ShownAt":
        # Keep the environment state parameter inferred by field notation on Lean 4.34.
        text = text.replace("= (LzSt.shown (lzOf q)).2", """=
    (LzSt.shown (lzOf (Q := (Env.rest M sem (SSA.SC.Pool.Env.liberal M sem E F) G
      (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs fun x => F x.env).Q) q)).2""")
    return text


def imports(stem, text):
    deps = re.findall(r"^import SSA\.SC\.Thread\.(PoolLazy\w*)$", text, re.M)
    earlier = {
        "PoolLazy": ["KrishnaswamiLazyBackOk.Thread.PoolLazy"],
        "PoolLazyBack": ["KrishnaswamiUnifCounting"],
        "PoolLazyFwdContLem": ["KrishnaswamiForwardGuard.Continuation.PoolLazyFwdContLem"],
        "PoolLazyFwdCont": ["KrishnaswamiForwardGuard.Continuation.PoolLazyFwdCont"],
        "PoolLazyS4": ["KrishnaswamiForwardS4.Thread.PoolLazyS4"],
        "PoolLazyFwd": ["KrishnaswamiForwardS4.Thread.PoolLazyFwd"],
        "PoolLazyPreKeep": ["KrishnaswamiUnifForward.Thread.PoolLazyPreKeep"],
    }
    if stem == "PoolLazyBackAux":
        deps = ["PoolLazy"]
    elif "PoolLazyBackAux" in deps:
        deps.extend(["PoolLazyBackHeap", "PoolLazyProph"])
    return ([ROOT + ".Thread." + m + ".Thms" for m in deps] +
            ["Silmaril.SSA." + m + ".Thms" for m in earlier.get(stem, [])])


def parameters():
    unused = {}
    for d in ["liberal-join", "unif-counting", "unif-forward"]:
        path = HERE.parent / d / "parameters.tsv"
        for line in path.read_text().splitlines()[1:]:
            stem, n, omit, args = line.split("\t")
            unused[stem, n] = omit, args
    unused["PoolLazyFwdContLem", "LzSt.shown_of_empty"] = ("explicit", "-")
    key = "PoolLazyBackInvThr", "own_fit_cell"
    unused[key] = ("[∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] "
                   + unused[key][0], "-")
    return unused


def links(stem, moved):
    if stem == "PoolLazy":
        return LEAF
    if stem == "PoolLazyFwd":
        return """export _root_.SSA.Vc314fd3e.SC.Pool (FwdHyp RoundPool)
export _root_.SSA.Ve4af7af9.SC.Pool (TakesOut slotTblEnv)
export _root_.SSA.V79f482db.SC.Pool (CopyKept)
namespace Env
export _root_.SSA.Vc314fd3e.SC.Pool.Env (goOn goOnMulAction)
end Env
namespace LibSt
export _root_.SSA.Vc314fd3e.SC.Pool.LibSt (noFree)
end LibSt
namespace LzSt
export _root_.SSA.Vc314fd3e.SC.Pool.LzSt (noFree)
end LzSt"""
    if stem == "PoolLazyPreKeep":
        return """export _root_.SSA.Vc314fd3e.SC.Pool (PreOut)
export _root_.SSA.V6807f849.SC.Pool (whole_fst part_fst_supp)
namespace Step
export _root_.SSA.V6807f849.SC.Pool.Step (doms learnt)
end Step
namespace TAct
export _root_.SSA.V6807f849.SC.Pool.TAct (dom_sub)
end TAct"""
    if stem == "PoolLazyBack":
        history = {n: (m, t, k) for path in [*counting.HISTORY, counting.DOC / "unif-counting-names.tsv"]
                   for m, n, t, k in (s.split("\t") for s in path.read_text().splitlines()[1:])}
        return exports((n, t) for n, (m, t, k) in history.items()
                       if m.startswith("PoolLazy") and not moved(n)
                       and k not in {"rec", "derived", "projection", "helper"}
                       and n.removeprefix(POOL) not in LEAF_NAMES)
    return ""


def split(inputs, mapping, skipped):
    files = {}
    unused = parameters()

    def moved(n):
        while n:
            if n in mapping:
                return True
            n = n.rpartition(".")[0]
        return False

    for stem, text in sorted(inputs.items()):
        defs, headers, bodies = [], [], []
        previous = {}
        for full, kind, ctx, mods, s in cmds(text):
            n = full.removeprefix(POOL)
            if kind.startswith("private "):
                if (stem, full) in skipped:
                    continue
            elif not moved(full):
                continue
            else:
                s = re.sub(r"^" + kind + r" \S+", kind + " " + n, s, count=1)
            if n in {"FwdStartOk", "FwdMoveContOk"}:
                thm = n[0].lower() + n[1:]
                mods = [re.sub(r"A proposition: it is not\s+proved\.",
                               "Krishnaswami proves this as `" + thm + "`.", m) for m in mods]
            s = adapt(stem, n, s)
            if kind == "theorem":
                headers.append((ctx, "\n".join([*mods, statement(s, n)])))
                previous[n] = proof_name(n)
            if kind == "theorem" or kind.startswith("private "):
                for before, after in previous.items():
                    s = re.sub(r"(?<![\w.])" + re.escape(before) + r"(?![\w'])", after, s)
                if stem == "PoolLazy":
                    s = re.sub(r"\bhb\.(smul|made_eq|made|known|grow)\b", r"hb.proof_\1", s)
                short = [m for m in mods if not m.startswith("/--")]
                bodies.append(proof(stem, n, ctx, short, s, unused))
            else:
                defs.append((ctx, "\n".join([*mods, s])))

        def emit(mod, deps, items, *, pf=None, exposed=False, aliases=""):
            imports = ["public import " + x for x in deps] + (["import " + pf] if pf else [])
            origin = (f"/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/{stem}.lean\n"
                      f"   Revision {PIN}. See NOTICES/KrishnaswamiSSA. -/")
            parts = ["module", "\n".join(imports), origin]
            if items or aliases:
                opens = ("universe u\nnamespace " + NS + "\nopen _root_.SSA.Pool Nom SepAlg\n"
                         "open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok "
                         "stripTok_empty stripTok_smul LibSt LbThr)\nopen scoped Pointwise ProdAlg")
                if stem.startswith("PoolLazyBackInv") or stem == "PoolLazyBackShared":
                    opens += ("\nopen _root_.SSA.SC.Pool (tk tk_join tk_hdl tk_cell tk_runTok tk_emp "
                              "tk_eq_of_snd tk_subset_left tk_subset_right tk_subset_supp tk_subset_supp_part)")
                if stem == "PoolLazyFwdCont":
                    opens += "\nopen _root_.SSA.V4e6bef02.SC.Pool (fwdCont_back_empty)"
                if stem.startswith("PoolLazyFwdCont"):
                    opens += ("\nopen _root_.SSA.V4e6bef02.SC.Pool (resume_start_prod exists_fresh_pairs "
                              "part_setThr_putTok slots_setThr_putTok supports_of_join supports_opt_of_val)")
                if stem == "PoolLazyS4":
                    opens += "\nopen _root_.SSA.V79f482db.SC.Pool (GivenChainOk StageOk)"
                    opens += "\nopen _root_.SSA.Vc314fd3e.SC.Pool (PEHyp)"
                parts += [("@[expose] " if exposed else "") + "public section",
                          opens, aliases, render(items), "end " + NS]
            content = "\n\n".join(x for x in parts if x)
            path = Path(mod.replace(".", "/") + ".lean")
            files[path] = ("\n".join(l.rstrip() for l in content.splitlines()) + "\n").encode()

        header, private = (r + ".Thread." + stem for r in [ROOT, PROOFS])
        deps = imports(stem, text)
        aliases = links(stem, moved)
        if defs or aliases:
            emit(header + ".Defs", deps, defs, exposed=True, aliases=aliases)
            deps = [header + ".Defs"]
        if bodies:
            emit(private, deps, bodies)
        emit(header + ".Thms", deps, headers, pf=private if bodies else None)
    return files
