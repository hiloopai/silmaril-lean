"""Regenerate Neel Krishnaswami's dependent S3 files from the two pinned Lean trees."""

from collections import defaultdict
from functools import cache
from importlib import import_module
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "split-s3"), str(HERE.parent / "forward-threads"), str(HERE.parent)]
import check_core as core
import owners
import threads
from split import BASE, NS, PIN, POOL, cmds, prior, proof, proof_name, render, statement

names = import_module("forward-names.check_source")
API = "Silmaril.SSA.KrishnaswamiSplitTransitions"
IMPL = "Silmaril.Proofs.SSA.KrishnaswamiSplitTransitions"
MAP = HERE / "f590ad4c.tsv"
INPUTS = HERE / "inputs.tsv"
DIRECT = ("theorem", "def", "structure", "instance")
DOCS = {
    **threads.DESCRIPTIONS,
    "FwdEnvERestOk": "The remaining environment moves after the quiet initial case.",
    "fwdThrStopOk": "A stopping thread of the rest is matched under the private-name guard.",
    "ftj_own": "Match a join at an entry of the own table. Its key is private by thPriv.",
    "S4KeepOk": (
        "Stage invariant at entry and preservation at every qualifying related endpoint.\n"
        "For real moves this includes the copy and payload conditions and privacy of the\n"
        "renamed id at a rest-thread stop. This is a premise of `fwdRunOk_of`."
    ),
    "ftj_copy": "The own table has no entry at a nonprivate thread name.",
    "ftd_own_copy": "A detach at a nonprivate own entry contradicts thread-table privacy.",
}


def path(module):
    return Path(module.replace(".", "/") + ".lean")


def history():
    inherited = owners.read_history()
    for p in ("13afee2b", "3d458426"):
        rows = prior.rows(HERE.parent / "forward-threads" / (p + ".tsv"))[1:]
        inherited.update({key: (stem, port, kind) for stem, key, port, kind in rows})
    return inherited


def earlier(stem):
    for root in ("ForwardThreads.PrivateSlots", "ForwardThreads.Thread", "ForwardNames.StandIns",
                 "ForwardNames.Thread", "FwdEnvRest.Thread", "StageInvariant.Thread", "ForwardHeap.Thread",
                 "ForwardHeap.Product", "ForwardStep.Thread", "FreeShown.Thread"):
        name = f"Silmaril.SSA.Krishnaswami{root}.{stem}.Thms"
        if path(name).is_file():
            return [name]
    return []


def scope(stem, body, inherited):
    result = ["open _root_.SSA.Pool Nom SepAlg",
              "open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)",
              "open _root_.SSA.Ve2a996fe.SC.Pool"]
    if stem == "PoolLazyS4Inv":
        result += ["open _root_.SSA.V79f482db.SC.Pool (GivenChainOk StageOk sdDark)",
                   "open _root_.SSA.Vc314fd3e.SC.Pool (PEHyp sdSys)",
                   "open _root_.SSA.SC.Pool (Rd Colours Rounds)",
                   "open _root_.SSA.Vcf4d4394.SC.Pool hiding NoExp NotGiven"]
    else:
        if stem.startswith("PoolLazyFwdCont"):
            result.append("open _root_.SSA.V4e6bef02.SC.Pool")
        result.append("open _root_.SSA.V15c66f83.SC.Pool")
    # Resolve only the unqualified occurrences. A dot on an existing carrier
    # can refer to a different edition from the one introducing a lemma.
    tokens = set(re.findall(r"(?<![.\w'])\w[\w']*", re.sub(r"/-.*?-/", "", body, flags=re.S)))
    selected = defaultdict(set)
    for k in tokens:
        if POOL + k not in inherited:
            continue
        _, target, _ = inherited[POOL + k]
        if target.split(".")[1] in {"Vf0941925", "V086d6bf5", "V96c4f21a", "V0ec8184a",
                                     "V30ccd958", "V13afee2b", "V3d458426"}:
            selected[target.rpartition(".")[0]].add(k)
    for ns, keys in sorted(selected.items()):
        result.append(f"open _root_.{ns} ({' '.join(sorted(keys))})")
    return "\n".join(["universe u", "namespace " + NS, *result, "open scoped Pointwise ProdAlg"])


def reductions(n, text):
    """Expose reflexive reductions where 4.34 and the pinned compiler simplify differently."""
    if n in {"fwdContStart", "FwdAtW.tbl_start", "fwdAt_start_at", "FwdAtW.heapRel"}:
        text = text.replace("FMap.dom_empty", "FMap.empty").replace("FMap.val_empty", "FMap.empty")
    if n in {"fwdContStart", "FwdAtW.rest_cfg0", "fwdAt_start_at", "fwd_own_fixed",
             "FwdAtW.tk_rest0", "FwdAtW.tkn_real_sub", "FwdAtW.tk_prod0"}:
        text = text.replace("Tbl.nil]", "Tbl.nil, FMap.empty]")
    changes = {
        "FwdAtW.rest_cfg0": [("simp [LzSt.start]", "exact FMap.smul_empty (bdPerm pre)")],
        "fwd_park_pool": [("rw [part_emp]\n    simp", "rw [part_emp]\n    exact Finset.disjoint_empty_left _")],
        "fwdStep_ret": [("subst ha; simp", "subst ha; simp [-Cfg.smul_out]"),
                         ("simp [Cfg.putOut]", "simp [Cfg.putOut, FMap.empty]")],
        "fee_start": [("simp [LzSt.start] at h", "simp [LzSt.start, FMap.empty] at h"),
                      ("hlibmv (fun l' _ => by simp)", "hlibmv (fun l' _ => by simp [FMap.empty])")],
        "fwdContStart": [
            ("by simpa using h3", "by\n      rw [NomSepAlg.smul_emp] at h3\n      exact h3"),
            ("Cfg.setThr] at h1", "Cfg.setThr, FMap.empty] at h1"),
            ("Cfg.setThr] using ha", "Cfg.setThr, FMap.empty] using ha"),
            ("Cfg.setThr] at ha", "Cfg.setThr, FMap.empty] at ha"),
            ("Cfg.setThr, cfg0, Tbl.nil,", "Cfg.setThr, Tbl.nil,"),
            ("LzThr.resume (by simp) (by simp)", "LzThr.resume (by simp [FMap.empty]) (by simp [FMap.empty])"),
        ],
        "ftd_own_copy": [("(hσl : ", "(_hσl : ")],
        "ftr_own_ok": [("split_ifs at htb with hc <;> first", "split_ifs at htb with hc; first")],
        "fwdStep_stop": [("subst hb; simp", "subst hb; simp [-Cfg.smul_pool]")],
        "fwdThrBaseOk": [("FMap.val_empty", "FMap.empty"), ("simp [Cfg.putOut]", "simp [Cfg.putOut, FMap.empty]")],
        "fty_priv": [("simp [tkn, cell] at hn", "simp [tkn, cell, FMap.empty] at hn")],
        # Direct reduction avoids regenerating another module's equations and match congruences.
        "fwdThrDetachOk": [("simp [MvLbl.given, Lbl.given]", "change s₀ ∪ ∅ ∪ ∅ = s₀\n    simp")],
    }
    for old, new in changes.get(n, []):
        text = text.replace(old, new)
    return text


def parts(stem, src, mapping, used):
    defs, headers, bodies, previous = [], [], [], {}
    for key, kind, ctx, mods, text in cmds(src):
        n = key.removeprefix(POOL)
        if kind.startswith("private "):
            if stem == "PoolLazyFwdKey":
                continue  # Neither private helper is used by these declarations.
        elif key not in mapping:
            continue
        else:
            prior.require(key not in used and mapping[key] == NS + "." + n, "Wrong target for " + key)
            used.add(key)
        if n == "tk_cfg_ext":
            # Keep the original instances in the private helper's signature.
            ctx, mods = (), []
            text = text.replace("tk_cfg_ext ", """tk_cfg_ext
    {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    """, 1)
        start = re.match(r"^" + kind + r" \S+", text)
        text = kind + " " + n + names.adapt(text[start.end():], stem, False)
        ctx = tuple(names.adapt(v, stem, False) for v in ctx)
        if n == "fwdThr_out_atW":
            i = text.index("Sum.inl (SSA.Vf0941925.SC.Pool.LzSt.ftbOut")
            text = text[:i] + text[i:].replace("LzSt.ftbOut x xp xg", "LzSt.ftbOut (Q := LibSt 𝔸 S W Fml Y E.Q) x xp xg")
        if n in DOCS:
            mods = ["/-- " + DOCS[n] + " -/"] + [a for a in mods if not a.startswith("/--")]
        mods = [re.sub(r"\bFwdAt\.(?!dirty\b)", "FwdAtW.", a) if a.startswith("/--") else a
                for a in mods]
        if kind == "theorem":
            headers.append((ctx, "\n".join([*mods, statement(text, n)])))
            previous[n] = proof_name(n)
        if kind == "theorem" or kind.startswith("private "):
            text = reductions(n, text)
            for before, after in previous.items():
                text = re.sub(r"(?<![.\w])" + re.escape(before) + r"(?![\w'])", after, text)
                if before.startswith("FwdAtW."):
                    field = before.split(".")[-1]
                    text = re.sub(r"(?<=\.)" + field + r"(?![\w'])", "proof_" + field, text)
            bodies.append(proof(stem, n, ctx, [a for a in mods if not a.startswith("/--")], text, {}))
        else:
            defs.append((ctx, "\n".join([*mods, text])))
    return defs, headers, bodies


def split(sources, stems):
    used, files = set(), {}
    mapping = dict(prior.rows(MAP))
    reserved = set(mapping) | set(dict(prior.rows(core.MAP)))
    inherited = {k: v for k, v in history().items() if k not in reserved}

    @cache
    def dependencies(stem):
        deps = []
        for m in re.findall(r"^import SSA\.SC\.Thread\.(PoolLazy\w+)\s*$", sources[stem], re.M):
            if m in core.STEMS:
                deps.append(f"{core.API}.Thread.{m}.Thms")
            elif m in stems:
                deps.append(f"{API}.Thread.{m}.Thms")
            else:
                deps.extend(earlier(m))
                if m.startswith(("PoolLazyFwd", "PoolLazyS4")):
                    deps.extend(dependencies(m))
        return deps

    for stem in sorted(stems):
        def emit(module, imports, items, private=None):
            lines = ["public import " + d for d in dict.fromkeys(imports)]
            if private:
                lines.append("import " + private)
            origin = (f"/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/{stem}.lean\n"
                      f"   Revision {PIN}. See NOTICES/KrishnaswamiSSA. -/")
            sections = ["module", "\n".join(lines), origin]
            if items:
                body = render(items)
                for pool in ("SSA.Pool.", "SSA.SC.Pool."):
                    body = body.replace(pool + pool, pool)
                section = "@[expose] public section" if module.endswith(".Defs") else "public section"
                sections += [section, scope(stem, body, inherited), body, "end " + NS]
            files[path(module)] = ("\n\n".join(sections).rstrip() + "\n").encode()

        defs, headers, bodies = parts(stem, sources[stem], mapping, used)
        imports = earlier(stem) + dependencies(stem)
        if not any(n.startswith((API, core.API)) for n in imports):
            imports.append(core.API + ".Thread.PoolLazyFwd.Thms")
        prefix, impl = API + ".Thread." + stem, IMPL + ".Thread." + stem
        if defs:
            emit(prefix + ".Defs", imports, defs)
            imports = [prefix + ".Defs"]
        extra = []
        if stem == "PoolLazyFwdThrJoinB":
            extra = [API + ".Thread.PoolLazyFwdThr" + k + ".Thms" for k in ("ForkA", "BaseA")]
        for key, topic in [("backInv_env_E", "PoolLazyBackInvEnv"), ("backInv_thr", "PoolLazyBackInvThr")]:
            if any("SSA.V30ccd958.SC.Pool." + key in text for _, text in bodies):
                extra.append("Silmaril.SSA.KrishnaswamiForwardHeap.Thread." + topic + ".Thms")
        emit(impl, imports + extra, bodies)
        emit(prefix + ".Thms", imports, headers, private=impl)
    prior.require(used == set(mapping), "Incomplete source split")
    return files
