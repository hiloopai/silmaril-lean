"""Split the two SC relational revisions by Neel Krishnaswami at 0ec8184a and 30ccd958."""

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "forward-step"))
import step

BASE = step.PIN
PRODUCT = "0ec8184ae625698120b233cec0121f25175dee98"
HEAP = "30ccd958f37d44b101d9d423e986ba6e81917c83"
PINS = [BASE, "1eaa5edfc4ace55f7076f6f0564048a37d27f58e",
        PRODUCT, "93f8ff1bd7b40d42a8aa91a18c10705537332d7c", HEAP]
ROOT = "Silmaril.SSA.KrishnaswamiForwardHeap"
PROOFS = "Silmaril.Proofs.SSA.KrishnaswamiForwardHeap"
GROUP = {PRODUCT: "Product", HEAP: "Thread"}
FWD = "PoolLazyFwd"
BACK = ("PoolLazyBackCase", "PoolLazyBackInvEnv", "PoolLazyBackInvThr", "PoolLazyBackOk", "PoolLazyBackPub")
PRIOR = step.guard.STEMS[step.guard.CONT] + step.STEMS + BACK
TOK = FWD + "Tok"
INV = FWD + "HeapInv"
STEMS = {BASE: PRIOR, PRODUCT: (*PRIOR, TOK), HEAP: (*PRIOR, TOK, INV + "A", INV)}
S = step.ROOT + ".Thread."
E = step.PRIOR
P = ROOT + ".Product."
T = ROOT + ".Thread."
HISTORY = [*step.HISTORY, step.DOC / "forward-step-15c66f83-names.tsv"]


def edition(stem, name, pin):
    n = name.removeprefix(step.POOL)
    if pin == HEAP and (stem.startswith(INV) or n in {
        "FwdAt.heapRel", "FwdHeapInv", "BackInvRestAt", "backInvOk", "backInv_pub",
        "backInv_env_E", "backInv_env_thr", "backInv_thr_own", "backInv_thr_out",
    }):
        return HEAP
    shared = {"FwdHyp", "FwdPhase", "fwdPhase_step", "fwdThr_quiet_base", "fwdCont_back_empty"}
    if n == "lib_part_smul" or (n.startswith(("Fwd", "fwd")) and n.split(".")[0] not in shared):
        return PRODUCT
    return None


def dep(stem, pin, text, changed):
    # Preserve direct imports, including the shared declarations of a mixed module.
    if pin == PRODUCT:
        base = {FWD: [S + FWD + "StepHeap.Defs"],
                "PoolLazyS4": [P + FWD + ".Thms", E + "PoolLazyS4.Defs"],
                FWD + "ContStart": [P + FWD + ".Thms", E + FWD + "ContLem.Thms"],
                FWD + "Cont": [P + FWD + "ContStart.Thms", E + FWD + "Cont.Thms"]}
        if stem in base:
            return base[stem]
        deps = []
        for m in re.findall(r"^import SSA\.SC\.Thread\.(\w+)$", text, re.M):
            if m in changed:
                deps.append(P + m + ".Thms")
            elif m == FWD + "StepHeap":
                deps.extend([P + FWD + "StepLem.Thms", S + m + ".Thms"])
            elif m == FWD + "StepTbl":
                deps.extend([P + FWD + "StepSkel.Thms", S + m + ".Thms"])
            else:
                deps.append(E + m + ".Thms")
        if stem in step.STEMS and any(edition(stem, n, pin) is None for n, *_ in step.chain.cmds(text)):
            deps.append(S + stem + ".Thms")
        return deps
    return {FWD: [P + FWD + ".Defs"],
            INV + "A": [T + FWD + ".Defs", E + "PoolLazyBackHeap.Thms"],
            INV: [T + INV + "A.Thms"],
            TOK: [T + INV + ".Thms", P + TOK + ".Thms"]}[stem]


def prep(stem, text, pin):
    if stem == FWD and pin == PRODUCT:
        text = text.replace("it is proved in `PoolLazyFwdHeapInv.lean`",
                            "the later proof is at 30ccd958, with fewer premises")
    return step.prepare(text)


def adapt(stem, text, pin):
    text = text.replace("x'.noFree.shown", "(SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.noFree x'))")
    text = text.replace("x'.shown", "(SSA.Ve2a996fe.SC.Pool.LzSt.shown x')")
    text = text.replace("LzSt.shown_of_empty", "SSA.Ve2a996fe.SC.Pool.LzSt.shown_of_empty")
    text = text.replace("congrArg LzSt.shown", "congrArg SSA.Ve2a996fe.SC.Pool.LzSt.shown")
    text = text.replace("sn :\n          LzSt", "sn : LzSt")
    if stem == FWD + "EnvLem":
        # The empty configuration already has a simp congruence theorem
        # in its original proof module. Reduce it before invoking simp.
        text = re.sub(r"^    rw \[hb(?:, h0)?\]$", r"\g<0>\n    unfold cfg0", text, flags=re.M)
        text = text.replace("simp only [inv_smul_smul] at this", "rw [inv_smul_smul] at this")
    if stem == TOK:
        if pin == HEAP:
            text = text.replace("FwdAt.tk_prod0", "SSA.V0ec8184a.SC.Pool.FwdAt.tk_prod0")
        text = text.replace("congrArg LzSt.prod", "congrArg SSA.V2a3fbcd1.SC.Pool.LzSt.prod")
        text = text.replace("tk_subset_right", "SSA.SC.Pool.tk_subset_right")
        text = text.replace("h.tkn_real_sub", "(FwdAt.proof_tkn_real_sub h)")
        text = text.replace("h.tkFreeR", "(FwdAt.proof_tkFreeR h)")
    if "Cont" not in stem:
        text = text.replace("stripTok_smul", "SSA.SC.Pool.stripTok_smul")
    text = text.replace("BigJoin.of_image", "SSA.V35c1ddb8.BigJoin.of_image")
    if "Cont" in stem:
        text = step.guard.adapt(text)
    return step.adapt(text)


def modules(inputs, pin):
    files = {}
    changed = {stem for stem, src in inputs.items()
               if any(edition(stem, n, pin) == pin for n, k, *_ in step.chain.cmds(src)
                      if not k.startswith("private "))}
    for stem in sorted(changed - set(BACK)):
        deps = dep(stem, pin, inputs[stem], changed)
        defs, heads, proofs = [], [], []
        earlier = {}
        for full, k, ctx, mods, body in step.chain.cmds(prep(stem, inputs[stem], pin)):
            private = k.startswith("private ")
            if private:
                if stem != TOK or pin != PRODUCT:
                    continue
            elif edition(stem, full, pin) != pin:
                continue
            n = full.removeprefix(step.POOL)
            if n in {"FwdStartOk", "FwdStepOk", "FwdMoveContOk"}:
                mods = [re.sub(r"A proposition: it is not\s+proved\.", f"See `f{n[1:]}`.", m) for m in mods]
            if k == "theorem":
                statement = adapt(stem, step.chain.statement(body, n), pin)
                heads.append((ctx, "\n".join([*mods, statement])))
                earlier[n] = step.chain.proof_name(n)
            if k == "theorem" or private:
                for x, y in earlier.items():
                    body = re.sub(r"(?<![.\w])" + re.escape(x) + r"(?![\w'])", y, body)
                if n in {"tk_cfg_ext", "fhi_tblL", "fhi_tblR", "fhi_rstL"}:
                    prefix = "private " if private else ""
                    body = prefix + step.chain.explicit(ctx, mods, body.removeprefix(prefix))
                    ctx = ()
                else:
                    body = "\n".join([*(m for m in mods if m.startswith("omit ")), body])
                proofs.append((ctx, adapt(stem, body, pin)))
            else:
                defs.append((ctx, "\n".join([*mods, adapt(stem, body, pin)])))
        header = ROOT + "." + GROUP[pin] + "." + stem
        impl = PROOFS + "." + GROUP[pin] + "." + stem

        def emit(name, items, expose=False, imp=""):
            uses = "\n".join(["public import " + d for d in deps] + ([imp] if imp else []))
            credit = (f"/- Neel Krishnaswami · ssa-v2 · {step.path(stem)}\n"
                      f"   Revision {pin}. See NOTICES/KrishnaswamiSSA. -/")
            parts = ["module", uses, credit]
            if items:
                ns = "SSA.V" + pin[:8] + ".SC.Pool"
                opens = ["open _root_.SSA.Pool Nom SepAlg",
                         "open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)",
                         "open _root_.SSA.Ve2a996fe.SC.Pool" + (" hiding FwdAt" if stem == TOK and pin == HEAP else ""),
                         "open _root_.SSA.V15c66f83.SC.Pool",
                         "open scoped Pointwise ProdAlg"]
                if pin == HEAP:
                    opens.append("open _root_.SSA.V0ec8184a.SC.Pool (FwdAt)")
                if stem.startswith(FWD + "Cont"):
                    opens.append("open _root_.SSA.V4e6bef02.SC.Pool")
                if stem == "PoolLazyS4":
                    opens.extend(["open _root_.SSA.V79f482db.SC.Pool (GivenChainOk StageOk)",
                                  "open _root_.SSA.Vc314fd3e.SC.Pool (PEHyp)"])
                parts += [("@[expose] " if expose else "") + "public section", "universe u",
                          "namespace " + ns, "\n".join(opens), step.chain.render(items), "end " + ns]
            lines = "\n\n".join(parts).splitlines()
            files[Path(name.replace(".", "/") + ".lean")] = ("\n".join(s.rstrip() for s in lines) + "\n").encode()

        if defs:
            emit(header + ".Defs", defs, expose=True)
            deps = [header + ".Defs"]
        if proofs:
            extra = "import all " + PROOFS + ".Product." + TOK if stem == TOK and pin == HEAP else ""
            if stem == INV:
                # Use the same topic's generated slot equations exactly once.
                extra = "import all " + PROOFS + ".Thread." + INV + "A"
            emit(impl, proofs, imp=extra)
        emit(header + ".Thms", heads, imp=("import " + impl if proofs else ""))
    return files


def rows(inputs, pin):
    old = {n: p for path in HISTORY for _, n, p, _ in step.prior_rows(path)}
    for stem, n, _, kind in step.chain.s4.forward.inventory(inputs):
        if n == step.POOL + "TakeChain":
            for line in (step.DOC / "forward-guard-4e6bef02-names.tsv").read_text().splitlines()[1:]:
                s, src, public, k = line.split("\t")
                if src.startswith(n + "."):
                    yield s, src, public, k
        owner = edition(stem, n, pin)
        p = n.replace("SSA.", "SSA.V" + owner[:8] + ".", 1) if owner else old[n]
        yield stem, n, p, kind
        if kind != "inductive" or owner != HEAP:
            continue
        name = n.removeprefix(step.POOL)
        constructors = {"FLx": ("tbl", "rst"), "FRx": ("tbl", "rho", "r0", "ph")}[name]
        for ctor in constructors:
            yield stem, n + "." + ctor, p + "." + ctor, "ctor"
        yield stem, n + ".rec", p + ".rec", "rec"
        for suffix in ("casesOn", "recOn"):
            yield stem, n + "." + suffix, p + "." + suffix, "def"
        for suffix, k in [("", "instance"), (".decEq", "def")]:
            q = "instDecidableEq" + name + suffix
            yield stem, step.POOL + q, "SSA.V30ccd958.SC.Pool." + q, k


def split(inputs, previous, pin):
    import back

    old = {n: b for text in previous.values() for n, k, _, _, b in step.chain.cmds(text)
           if not k.startswith("private ")}
    # HeapRel moved and binds its two result types locally. The compiler
    # checks the full telescope and data at its original public owner.
    if pin == PRODUCT:
        n = step.POOL + "HeapRel"
        old[n] = old[n].replace("def HeapRel (", "def HeapRel {X X' : Type u} (", 1)
    for stem, src in inputs.items():
        for n, k, _, _, b in step.chain.cmds(src):
            if not k.startswith("private ") and edition(stem, n, pin) != pin and old.get(n) != b:
                raise ValueError(f"Changed shared declaration: {n}")
    files = modules(inputs, pin)
    if pin == HEAP:
        files.update(back.modules(inputs, previous, Path(".")))
    return files, step.table(list(rows(inputs, pin)))
