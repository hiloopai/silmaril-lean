"""Adapt Neel Krishnaswami's probe chain and two successive S4 revisions."""

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "forward-s4"))
import s4
from s4 import DOC, FWD, POOL, S4, START, cmds, path, render, statement, table
from forward import proof_name
from port import explicit

BASE = s4.LABEL
CHAIN = "12a1dcfa25edb35efda91b7370db4d45d2fa11b1"
SUPPORT = "e0e5f17e43374716da33145316c1971267c7fd24"
PHASE = "c44d1a9d3a0624998e63e1219a4112ad1ee31bd5"
PINS = [BASE, "9fd9bc64be015a845bfc375dda2c00d995fec7a4",
        CHAIN, "9bfe0d115dbad4b37730a1e932284fcbdbb04006",
        SUPPORT, "0d46fdb0d8893f4fc78f1d9bfaf4b0e60d5eefd2",
        "256dcb7195037c75302c0197831a671cb65415e3", PHASE]
ROOT = "Silmaril.SSA.KrishnaswamiForwardChain"
PROOFS = "Silmaril.Proofs.SSA.KrishnaswamiForwardChain"
HISTORY = [*s4.HISTORY, DOC / "forward-s4-85664de6-names.tsv", DOC / "pe-known-names.tsv"]
LEM, RESULT = "PoolLazyS4ChainLem", "PoolLazyS4Chain"
STEMS = (FWD, START, S4, LEM, RESULT)
GROUP = {CHAIN: "Thread", SUPPORT: "Support", PHASE: "Phase"}
CHANGES = s4.LABELLED | {"FwdAt", "FwdStartOk", "FwdStepOk", "fwdStartOk"}


def fresh(stem, name, pin):
    if stem in (LEM, RESULT):
        return pin == CHAIN
    return pin != CHAIN and name.removeprefix(POOL).split(".")[0] in CHANGES


def owners(inputs, pin):
    old = {s: p for line in HISTORY[-2].read_text().splitlines()[1:]
           for _, s, p, _ in [line.split("\t")]}
    for stem, n, _, k in s4.inventory(inputs, indexed=True):
        if stem in (LEM, RESULT) or fresh(stem, n, pin):
            rev = CHAIN if stem in (LEM, RESULT) else pin
            p = n.replace("SSA.", "SSA.V" + rev[:8] + ".", 1)
        else:
            p = old[n]
        yield stem, n, p, k


def dependencies(pin):
    group = ROOT + "." + GROUP[pin] + "."
    shared = s4.ROOT + ".Thread."
    return {
        FWD: [shared + FWD + ".Shared.Defs"],
        START: [group + FWD + ".Defs"],
        S4: [shared + S4 + ".Shared.Defs", group + FWD + ".Thms"],
        LEM: [shared + S4 + ".Shared.Defs",
              "Silmaril.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEGiven.Thms"],
        RESULT: [group + LEM + ".Thms"],
    }


def adapt(text):
    return s4.adapt(text.replace("hl.takesPool", "IsTake.proof_takesPool hl")
                     .replace("hG.pre_snoc", "Script.Ok.proof_pre_snoc hG"))


def generate(inputs, previous, pin, *, root, group, deps_by_stem, fresh, adapt, inherited, extra_opens):
    """Separate proof bodies and keep earlier owners for unchanged declarations."""
    def unchanged(group):
        return {n: (k, ctx, b) for stem, src in group.items()
                for n, k, ctx, _, b in cmds(src) if not fresh(stem, n, pin)}

    if unchanged(inputs) != unchanged(previous):
        raise ValueError(f"Changed shared declaration at {pin}")
    files = {}
    for stem, deps in deps_by_stem.items():
        defs, headers, bodies = [], [], []
        earlier = {}
        for full, kind, ctx, mods, text in cmds(inputs[stem]):
            if not fresh(stem, full, pin):
                continue
            n = full.removeprefix(POOL)
            if n == "FwdStartOk":
                mods = [m.replace("A proposition: it is not proved.",
                                  "See `fwdStartOk` in `PoolLazyFwdStart` for the proof.") for m in mods]
            if kind == "theorem":
                headers.append((ctx, "\n".join([*mods, adapt(statement(text, n))])))
                earlier[n] = proof_name(n)
                for before, after in earlier.items():
                    text = re.sub(r"(?<![\w.])" + re.escape(before) + r"(?![\w'])", after, text)
                # Keep inherited instances even when the proof does not use them.
                if n in inherited:
                    text = explicit(ctx, mods, text)
                    ctx = ()
                else:
                    text = "\n".join([*(m for m in mods if m.startswith("omit ")), text])
                bodies.append((ctx, adapt(text)))
            else:
                defs.append((ctx, "\n".join([*mods, adapt(text)])))

        def emit(module, deps, items, *, exposed=False, imp=None):
            credit = f"/- Neel Krishnaswami · ssa-v2 · {path(stem)}\n   Revision {pin}. See NOTICES/KrishnaswamiSSA. -/"
            uses = ["public import " + d for d in deps] + (["import " + imp] if imp else [])
            parts = ["module", "\n".join(uses), credit]
            if items:
                ns = "SSA.V" + pin[:8] + ".SC.Pool"
                opens = ["open _root_.SSA.Pool Nom SepAlg",
                         "open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)",
                         "open _root_.SSA.V710257e1.SC.Pool",
                         "open _root_.SSA.Vc314fd3e.SC.Pool hiding FwdAt CopyKept FwdStartOk FwdStepOk FwdMoveOk",
                         "open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)",
                         "open _root_.SSA.V79f482db.SC.Pool hiding FwdAt FwdStepOk FwdStartOk",
                         "open scoped Pointwise ProdAlg"]
                opens += extra_opens(stem)
                parts += [("@[expose] " if exposed else "") + "public section", "universe u",
                          "namespace " + ns, "\n".join(opens), render(items), "end " + ns]
            files[Path(module.replace(".", "/") + ".lean")] = (
                "\n".join(line.rstrip() for line in "\n\n".join(parts).splitlines()) + "\n").encode()

        mod = "." + group + "." + stem
        header, private = root + mod, root.replace("Silmaril.SSA.", "Silmaril.Proofs.SSA.") + mod
        if defs:
            emit(header + ".Defs", deps, defs, exposed=True)
            deps = [header + ".Defs"]
        if bodies:
            emit(private, deps, bodies)
        if headers or defs:
            emit(header + ".Thms", deps, headers, imp=private if bodies else None)
    return files


def split(inputs, previous, pin):
    extra = ["open _root_.SSA.Veacde6ef.SC.Pool", "open _root_.SSA.SC.Pool.Script (Mv)"]
    files = generate(inputs, previous, pin, root=ROOT, group=GROUP[pin], deps_by_stem=dependencies(pin),
                     fresh=fresh, adapt=adapt, inherited={"IsTake.takesPool", "sdDark.reach_sdSys", "dark_replay"},
                     extra_opens=lambda _: extra if pin == CHAIN else [])
    return files, table(list(owners(inputs, pin)))
