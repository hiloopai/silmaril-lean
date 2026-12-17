"""Adapt Neel Krishnaswami's round steps and two move decompositions at 15c66f83."""

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "forward-guard"))
import guard
from guard import DOC, POOL, chain, path, table

BASE = "e2a996fe3f3f08d3454da360d261b7ca5561746a"
NOTE = "5169e58e55b22d5b303b81b8404e46f0daee0494"
PIN = "15c66f83a0031b17f41e3aecef9629df9981d07f"
PINS = [BASE, NOTE, PIN]
ROOT = "Silmaril.SSA.KrishnaswamiForwardStep"
PROOFS = "Silmaril.Proofs.SSA.KrishnaswamiForwardStep"
GROUP = {PIN: "Thread"}
SHOWN = Path("tests/ssa/free-shown/e2a996fe.tsv")
HISTORY = [*guard.HISTORY, DOC / "forward-guard-4e6bef02-names.tsv", SHOWN]
STEMS = tuple("PoolLazyFwd" + k for k in (
    "Step", "StepAcq", "StepAct", "StepDes", "StepDetach", "StepFork",
    "StepHeap", "StepJoin", "StepLem", "StepNew", "StepRel", "StepRet",
    "StepSel", "StepSkel", "StepStop", "StepTbl",
    "Env", "EnvLem", "EnvQ", "Thr", "ThrLem"))
CONTRACTS = ("PoolLazyFwd", "PoolLazyS4")
PRIOR = "Silmaril.SSA.KrishnaswamiFreeShown.Thread."
DEPS = {
    "PoolLazyFwd": PRIOR + "PoolLazyFwd.Thms",
    "PoolLazyBackAux": PRIOR + "PoolLazyBackAux.Thms",
    "PoolLazyBackInvStep": PRIOR + "PoolLazyBackInvStep.Thms",
    "PoolLazyPreKeep": PRIOR + "PoolLazyPreKeep.Thms",
}


def prior_rows(file):
    """Expand the two-column free-copy delta for the shared compiler exporter."""
    if file != SHOWN:
        for line in file.read_text().splitlines()[1:]:
            yield tuple(line.split("\t")[:4])
        return
    prior = {n: (s, p, k) for f in HISTORY[:-1] for s, n, p, k in prior_rows(f)}
    moved = dict(line.split("\t") for line in SHOWN.read_text().splitlines())
    new = {POOL + "LzSt." + k for k in ("shown_start", "shown_cell_nf", "shown_cell_val")}
    if moved.keys() - prior.keys() != new:
        raise ValueError("Unexpected new declaration in the free-copy edition")
    for n, p in moved.items():
        s, _, k = prior.get(n, ("PoolLazy", "", "theorem"))
        yield s, n, p, k
        if k not in {"structure", "inductive"}:
            continue
        # Reindex the generated family only. Named theorems about a
        # carrier keep their individual owners in the explicit maps.
        for key, (stem, _, kind) in prior.items():
            if key.startswith(n + ".") and kind in {"ctor", "rec", "projection", "helper", "derived"}:
                yield stem, key, p + key[len(n):], kind


def dependencies(inputs):
    modules = {stem: ROOT + ".Thread." + stem + ".Thms" for stem in STEMS}
    modules.update(DEPS)
    return {stem: [modules[name] for name in re.findall(r"^import SSA\.SC\.Thread\.(\w+)$", text, re.M)]
            for stem, text in inputs.items()}


def opens(_stem):
    return ["open _root_.SSA.Ve2a996fe.SC.Pool"]


INHERITED = {"cfg_ext", "cfg0_slots", "fitsAt_round", "tbl_ext", "slotsTblEnv_eq",
             "shown_start_eq", "fwdThr_quiet_base", "RoundPool.out_empty", "fwdPhase_step",
             "mem_tblEnv_lock", "mem_tblEnv_ent", "not_mem_tblEnv", "backTbl_sel_lk",
             "backTbl_lk", "BackPool.of_th", "lk_of_part_cell", "th_of_part_hdl",
             "backTbl_th", "BackPool.of_th_dom", "backTbl_lk_read", "backTbl_th_read"}


def prepare(text):
    # Two source docstrings describe the obstruction before FwdAt.gKnown.
    text = text.replace("**Not provable from `FwdAt` as stated**, for the reason of `FwdThrForkOk`:",
                        "**Historical obstruction before `FwdAt.gKnown`**, as in `FwdThrForkOk`:")
    # Dot notation for a lemma added outside the type's first namespace.
    for receiver, kind, field in [
        ("h", "FwdAt", "restPool"), ("hat", "FwdAt", "rest_cfg0"),
        ("hat", "FwdAt", "tbl_start"), ("hat", "FwdAt", "restOut_none"),
        ("hR", "RoundPool", "out_empty"), ("hround", "RoundPool", "out_empty"),
    ]:
        text = text.replace(f"{receiver}.{field}", f"{kind}.{field} {receiver}")
    # Keep arguments of cfg0 out of the inherited-binder scan.
    return text.replace("cfg0_slots : (cfg0 S X :", "cfg0_slots : ((cfg0 S X) :")


def adapt(text):
    # Use the versioned projection on the original LzSt carrier.
    text = re.sub(r"(x|\(LzSt\.start [^\n]*?\))\.shown\b",
                  r"(SSA.Ve2a996fe.SC.Pool.LzSt.shown \1)", text)
    text = text.replace("LzSt.shown_start", "SSA.Ve2a996fe.SC.Pool.LzSt.shown_start")
    for state in ("ol", "(θ' • o)", "(θ' • o')"):
        text = text.replace(state + ".noFree", f"(LibSt.noFree {state})")
    text = re.sub(r"\bLbThr\b", "SSA.SC.Pool.LbThr", text)
    text = text.replace("all_goals rfl", "rfl")
    return chain.s4.adapt(text)


def split(inputs, previous, pin):
    if set(previous) != set(CONTRACTS) or any(inputs[s] != previous[s] for s in CONTRACTS):
        raise ValueError("Changed forward or run hypotheses")
    inputs = {s: text for s, text in inputs.items() if s not in previous}
    if pin != PIN or set(inputs) != set(STEMS):
        raise ValueError("Expected just the 21 new SC thread modules")
    rows = [(stem, n, n.replace(POOL, "SSA.V15c66f83.SC.Pool.", 1), kind)
            for stem, src in inputs.items() for n, kind, *_ in chain.cmds(src)]
    if len({r[1] for r in rows}) != 100 or len(rows) != 100:
        raise ValueError("Expected 100 distinct source declarations")
    inputs = {s: prepare(v) for s, v in inputs.items()}
    files = chain.generate(inputs, {}, PIN, root=ROOT, group="Thread", deps_by_stem=dependencies(inputs),
                           fresh=lambda *_: True, adapt=adapt, inherited=INHERITED, extra_opens=opens)
    # The e2a996fe headers select the first owners. Do not put rival
    # versions of the same predicates in scope.
    for f, data in files.items():
        files[f] = re.sub(rb"^open _root_\.SSA\.V(710257e1|c314fd3e|79f482db)\..*\n",
                          b"", data, flags=re.M)
    return files, table(rows)
