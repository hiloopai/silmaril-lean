"""Adapt Neel Krishnaswami's base-move guard, probe theorem and continuation proof."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "forward-chain"))
import chain
from chain import DOC, FWD, POOL, RESULT, S4, path, s4, table

BASE = "2d0080c609ab86c94ceec0991a2a93b69b488fdf"
GUARD = "77bedd6d476ff1e4d0703cf224f424498ba00d88"
CONT = "4e6bef02fc7818ad1ba39a0316a1411f8fb6bed8"
PINS = [BASE, "c271ba4ae812b83e3535a111c5c8bb0aec9168d8",
        "829451161427c3fb918b19013d09fedb7e80e20b", GUARD,
        "f6b4afb15e51f9be027e83539f3334194d199aa7", CONT]
ROOT = "Silmaril.SSA.KrishnaswamiForwardGuard"
PROOFS = "Silmaril.Proofs.SSA.KrishnaswamiForwardGuard"
GROUP = {GUARD: "Thread", CONT: "Continuation"}
LEM, FIRST, LAST = "PoolLazyFwdContLem", "PoolLazyFwdContStart", "PoolLazyFwdCont"
STEMS = {BASE: chain.STEMS, GUARD: chain.STEMS, CONT: (*chain.STEMS, LEM, FIRST, LAST)}
HISTORY = [*chain.HISTORY, DOC / "forward-chain-c44d1a9d-names.tsv"]
CHANGES = {"FwdMoveEnvOk", "FwdMoveOk", "fwdMoveOk_of", "FwdRunOk", "givenChainOk"}


def version(stem, n):
    if stem in (LEM, FIRST, LAST):
        return CONT
    if n.removeprefix(POOL) in CHANGES:
        return GUARD
    return None


def owners(inputs):
    old = {s: p for line in HISTORY[-1].read_text().splitlines()[1:]
           for _, s, p, _ in [line.split("\t")]}
    for stem, n, _, k in s4.inventory(inputs, indexed=True):
        pin = version(stem, n)
        p = n.replace("SSA.", "SSA.V" + pin[:8] + ".", 1) if pin else old[n]
        yield stem, n, p, k


def dependencies(pin):
    phase = chain.ROOT + ".Phase.PoolLazyFwd.Defs"
    if pin == GUARD:
        return {FWD: [phase],
                S4: [s4.ROOT + ".Thread.PoolLazyS4.Shared.Defs", ROOT + ".Thread.PoolLazyFwd.Thms"],
                RESULT: [chain.ROOT + ".Thread.PoolLazyS4Chain.Thms",
                         "Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPERun.Thms"]}
    return {LEM: [phase], FIRST: [ROOT + ".Continuation." + LEM + ".Thms"],
            LAST: [ROOT + ".Continuation." + FIRST + ".Thms"]}


def opens(stem):
    if stem == RESULT:
        return ["open _root_.SSA.V12a1dcfa.SC.Pool (givenChainOk_of)",
                "open _root_.SSA.V2d0080c6.SC.Pool (peOkKn)"]
    return ["open _root_.SSA.Vc44d1a9d.SC.Pool (FwdAt FwdMoveTo FwdStepOk FwdMoveThrOk FwdMoveContOk)"]


def adapt(text):
    text = text.replace("x'.noFree", "(LzSt.noFree x')").replace("hR.drop", "RoundPool.drop hR")
    text = text.replace("FinPerm.mul_swap_conj", "SSA.SC.Pool.FinPerm.mul_swap_conj")
    text = text.replace("LzSt.mk.injEq", "_root_.SSA.V2a3fbcd1.SC.Pool.LzSt.mk.injEq")
    text = text.replace("stripTok_smul", "SSA.SC.Pool.stripTok_smul")
    # Reduce the specific continuation, without re-emitting equations
    # of the imported label function in the proof module.
    text = text.replace(" with hlz\n", """ with hlz
  have given : lz.given = {θ s} ∪ (supp (τz (θ • zz)) ∪
      (supp (θ • rp) ∪ supp (σ.tok.val (θ s)))) := rfl
""")
    text = text.replace("simp [hlz, MvLbl.given", "simp [given")
    return s4.adapt(text)


def split(inputs, previous, pin):
    inherited = {"fwdCont_back_empty", "resume_start_prod", "part_setThr_putTok", "slots_setThr_putTok", "RoundPool.drop",
                 "RoundPool.part_eq", "filter_slots_drop", "part_drop_tbl", "LzSt.shown_of_empty"}
    files = chain.generate(inputs, previous, pin, root=ROOT, group=GROUP[pin],
                           deps_by_stem=dependencies(pin), fresh=lambda s, n, p: version(s, n) == p,
                           adapt=adapt, inherited=inherited, extra_opens=opens)
    return files, table(list(owners(inputs)))
