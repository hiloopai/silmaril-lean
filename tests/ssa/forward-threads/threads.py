"""Split Neel Krishnaswami's two SC rest-thread editions into first-owner modules."""

from functools import cache
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "unif-forward"))
from forward import POOL, cmds, inventory, path, statement, table
from port import explicit, proof_name

BASE = "96c4f21acce798cf04d904aef15fc5d696b0917c"
FIRST = "13afee2b9ea47c395b04dd782f6372515c7e0a50"
LAST = "3d458426bf8193e9c250397f91c85c21fafa2091"
PINS = [BASE, "74cff3a4324ee47273c21a1e514d3c0497fcc63a", FIRST,
        "dab6f09e8a0c219266cbc9c4d905e2f64ebe81ce", LAST]
ROOT = "Silmaril.SSA.KrishnaswamiForwardThreads"
GROUP = {FIRST: "Thread", LAST: "PrivateSlots"}

# Preserve the complete public binders even where some instances are unused in the proof.
EXPLICIT = set("""
PrivOk.anti fta_shown_eq_priv fta_tkn_stripTok_sub ftd_prod_detach ftd_prod_park ftd_prod_thr
ftj_filter_erase ftj_prod_join ftj_setRest_join ftn_newlock_prod ftn_shown_eq ftr_prod_rel
ftr_shown_eq fts_prod_thIns_running fts_real fts_setRest_join fts_shown_erase fts_strip_runTok
fty_destroy_prod fwdp_cpHeld fwdp_move fwdp_move_lk fwdp_release_free fwdp_step fwdp_step_held
fwdp_step_lk fwdp_step_pool fwdp_tokSame keys_fin tk_bigJoin_sub tk_cfg_ext tk_slot_sub
""".split())


def namespace(pin):
    return f"SSA.V{pin[:8]}.SC.Pool"


def records(inputs):
    result = {}
    for stem, src in sorted(inputs.items()):
        for full, kind, ctx, mods, text in cmds(src):
            n = full.removeprefix(POOL)
            if n in result or full == n:
                raise ValueError(f"Duplicate or out-of-scope name {full}")
            args = [m for m in mods if not m.startswith("/--")]
            docs = [m for m in mods if m.startswith("/--")]
            result[n] = stem, kind, ctx, args, text, docs
    return result


def depends_on_state(decls):
    """Follow types of theorems and bodies of definitions. Checked against Lean exports."""
    changed = {"FwdAt"}
    while True:
        size = len(changed)
        used = re.compile(r"(?<![.\w])(" + "|".join(map(re.escape, sorted(changed))) + r")(?!['\w])")
        for n, (_, kind, _, _, text, _) in decls.items():
            if "theorem" in kind:
                text = statement(text, n).rsplit(" :=\n  ", 1)[0]
            if used.search(re.sub(r"/-.*?-/", "", text, flags=re.S)):
                changed.add(n)
        if size == len(changed):
            return changed


def select(decls, previous, pin):
    if previous.keys() - decls.keys():
        raise ValueError(f"Removed name at {pin}")
    new = decls.keys() - previous.keys()
    if pin == LAST:
        new.update(depends_on_state(decls))
    for n in decls.keys() - new:
        # Case comments can change even when the declaration is reused.
        if previous[n][:-1] != decls[n][:-1]:
            raise ValueError(f"Changed script under reused name {n}")
    return {n for n in new if not decls[n][1].startswith("private ")}


def names(inputs, owned):
    for stem, n, _, kind in inventory(inputs):
        key = n.removeprefix(POOL)
        parent = key
        while parent:
            if parent in owned:
                yield stem, n, namespace(owned[parent]) + "." + key, kind
                break
            parent = parent.rpartition(".")[0]


def proof(text, n, earlier):
    for before, after in earlier.items():
        if before.startswith("FwdAt.") and before != n:
            text = re.sub(r"(?<!FwdAt)\." + before[6:] + r"\b", "." + after[6:], text)
        text = re.sub(r"(?<![\w.])" + re.escape(before) + r"(?![\w'])", after, text)
    text = text.replace("split_ifs at htb with hc <;> first",
                        "split_ifs at htb with hc\n        first")
    text = text.replace("cpHeld := fun ℓ R h => by simp [x', Cfg.putTok, Cfg.setThr, cfg0, Tbl.nil]",
                        "cpHeld := fun ℓ R h => by simp [x', Cfg.putTok, Cfg.setThr, Tbl.nil]")
    if n.startswith("fwdStep_"):
        text = text.replace("\n    all_goals rfl", "\n    rfl")
    # Rewriting ftrN emits a second equation in each elaboration of the release proof.
    return text.replace("by rw [hn, ftrN, FinPerm.apply_inv_self]", "FinPerm.apply_inv_self bd (θ ℓ)")


# Some source comments describe obstructions at earlier hypotheses. State the
# actual obligation here without transferring an earlier refutation to a new type.
DESCRIPTIONS = {
    "FwdEnvOldMakeOk": "Old-thread case when the liberal environment's free set changes.",
    "FwdEnvOldAfterOk": "Old-thread case with an occupied rest and unchanged free set.",
    "FwdEnvOldOk": "Forward obligation for a step of an old thread in the liberal environment.",
    "FwdEnvEOk": "Forward obligation for a move of the underlying environment.",
    "FeeAfterQuietOk": "Quiet environment move with an occupied rest and a changed product.",
    "FeeAfterNodeOk": "Node-labeled environment move with an occupied rest.",
    "fwdEnvERestOk": "The environment case follows from the two remaining cases with an occupied rest.",
    "FwdStepOk": "Round-pool step obligation. See `fwdStepOk`.",
    "FwdStartOk": "Entry obligation for the two pools with empty rest. See `fwdStartOk`.",
    "FwdMoveContOk": "Move that collects a result for the continuation. See `fwdMoveContOk`.",
    "FwdThrBaseOk": "Quiet rest-thread move. See `fwdThrBaseOk`.",
    "FwdThrForkOk": "Fork by a thread of the rest. See `fwdThrForkOk`.",
    "FwdThrNewlockOk": "Lock creation by a thread of the rest. See `fwdThrNewlockOk`.",
    "FtsGapOk": "A clean stop outside the private names that fails the token or cell condition.",
    "FtaCopyOk": "Acquire a free copy in the own table at a name outside `priv`.",
    "FtaOutOk": "No free copy. The renamed part is supported away from the predicted names.",
    "FtaBindOk": "No free copy. The support of the renamed part meets the predicted names.",
    "FtjOutOk": "Join with no own entry and no predicted name in the support of the renamed part.",
    "FtjBindOk": "Join with no own entry and a predicted name in the support of the renamed part.",
    "FtrCopyDirtyOk": "Release at a nonprivate copy with a dirty payload.",
    "FtrOutOk": "Release without a copy. The payload is clean and has no token at a private name.",
    "FtrFlushOk": "Release at a copy. The payload is clean and has no token at a private name.",
    "FtrPrivTkOk": "The release payload is clean but has a token at a private name.",
    "FtyOutOk": "Destroy without a free copy. Neither the name nor the payload mentions a prediction.",
    "FtyBindOk": "Destroy without a free copy. The name or payload mentions a prediction.",
}


def parts(decls, stem, owned, adapt):
    defs, headers, bodies = [], [], []
    earlier = {}
    for n, (s, kind, ctx, args, text, docs) in decls.items():
        private = kind.startswith("private ")
        if private and stem == "PoolLazyFwdKey":
            continue  # Neither of the two versioned declarations uses these helpers.
        if s != stem or (not private and n not in owned):
            continue
        if n in DESCRIPTIONS:
            docs = ["/-- " + DESCRIPTIONS[n] + " -/"]
        if not private:
            is_thm = kind == "theorem"
            sig = statement(text, n) if is_thm else text
            (headers if is_thm else defs).append((ctx, "\n".join([*args, *docs, adapt(sig)])))
            if not is_thm:
                continue
            earlier[n] = proof_name(n)
        if n in EXPLICIT:
            text = ("private " if private else "") + explicit(ctx, args, text.removeprefix("private "))
            ctx, args = (), []
        bodies.append((ctx, "\n".join([*args, proof(adapt(text), n, earlier)])))
    return defs, headers, bodies


def split(editions, previous_modules, opens, adapt, render):
    files, tables = {}, {}
    links, owned = previous_modules.copy(), {}
    previous = records(editions[BASE])

    def save(mod, paragraphs):
        target = Path(mod.replace(".", "/") + ".lean")
        if target in files:
            raise ValueError(f"Duplicate module {mod}")
        text = "\n\n".join(paragraphs)
        files[target] = ("\n".join(s.rstrip() for s in text.splitlines()).strip() + "\n").encode()

    def header(mod, imports, doc):
        save(mod, ["module", "\n".join("public import " + p for p in imports), doc])

    for pin, group in GROUP.items():
        inputs = editions[pin]
        decls = records(inputs)
        fresh = select(decls, previous, pin)
        reused = owned.keys() - fresh
        owned.update(dict.fromkeys(fresh, pin))
        tables[pin] = table(list(names(inputs, owned)))
        stems = sorted({decls[n][0] for n in fresh})
        old = links.copy()
        prefix = ROOT + "." + group
        used = {s: re.findall(r"^import SSA.SC.Thread\.(\w+)", t, re.M) for s, t in inputs.items()}
        links.update({s: prefix + "." + s + ".Thms" for s in stems})

        # Imports of unchanged modules may stop at an earlier relation. Also
        # import the nearest changed modules along each original import path.
        @cache
        def frontier(s):
            if s in stems:
                return [links[s]]
            return [m for u in used.get(s, []) for m in frontier(u)]

        def_stems = []
        for stem in stems:
            uses = [links[s] for s in used[stem]]
            if any(row[0] == stem and n not in fresh and not row[1].startswith("private ")
                   for n, row in previous.items()):
                uses.append(old[stem])
            uses += [m for s in used[stem] for m in frontier(s)]
            if stem == "PoolLazyFwdEnvERestC":
                uses.append(old["PoolLazyBackInvEnv"])
            uses = list(dict.fromkeys(uses))
            credit = (f"/- Neel Krishnaswami · ssa-v2 · {path(stem)}\n"
                      f"   Revision {pin}. See NOTICES/KrishnaswamiSSA. -/")

            def emit(mod, items, hidden=None, expose=False):
                imports = ["public import " + m for m in uses]
                if hidden:
                    imports.append("import " + hidden)
                section = ["module", "\n".join(imports), credit]
                if items:
                    material = render(items)
                    scope = opens(pin, stem, material)
                    tokens = re.findall(r"[\w']+", re.sub(r"/-.*?-/|--[^\n]*", "", material, flags=re.S))
                    shared = sorted(reused.intersection(tokens))
                    if shared:
                        scope += ["open _root_." + namespace(FIRST) + " (" + " ".join(shared) + ")"]
                    ns = namespace(pin)
                    section += [("@[expose] " if expose else "") + "public section", "universe u",
                                "namespace " + ns, "\n".join(scope), material, "end " + ns]
                save(mod, section)

            mod = prefix + "." + stem
            pf = mod.replace("Silmaril.SSA.", "Silmaril.Proofs.SSA.")
            defs, headers, bodies = parts(decls, stem, fresh, lambda text: adapt(stem, text))
            if defs:
                emit(mod + ".Defs", defs, expose=True)
                uses = [mod + ".Defs"]
                def_stems.append(uses[0])
            if bodies:
                emit(pf, bodies)
            emit(mod + ".Thms", headers, hidden=pf if bodies else None)
        for suffix, mods in (("Defs", def_stems), ("Thms", [prefix + ".Defs", *[links[s] for s in stems]])):
            header(prefix + "." + suffix, mods,
                   f"/-! Neel Krishnaswami’s SC forward {suffix.lower()} at {pin[:8]}. See NOTICES/KrishnaswamiSSA. -/")
        previous = decls
    for suffix in ("Defs", "Thms"):
        uses = [ROOT + ".Defs"] if suffix == "Thms" else []
        uses += [ROOT + "." + group + "." + suffix for group in GROUP.values()]
        header(ROOT + "." + suffix, uses,
               "/-! Neel Krishnaswami’s SC forward proofs before and after strengthening the private-slot conditions. -/")
    return files, tables
