"""Adapt Neel Krishnaswami’s SC forward and S4 declarations at 79f482db and 85664de6."""

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "unif-forward"))
import forward
from forward import DOC, FWD, POOL, cmds, path, render, statement, table

BASE = "eacde6ef2bf24484bb990e54ee63f9546111c73c"
PLAN = "51c2e261c3e35650e70d1e781781212c610374a4"
PIN = "79f482db6a92dbb0509b36a24a5344ffa65aabf9"
NOTE = "6f4bc0aba02bd9575f25371ba81aaa6c9a5c4247"
ISSUE = "b4b5a438ad4330498551e00eae084e3eab5c8a17"
LABEL = "85664de666a61232c550a7f2165b318791325720"
PINS = [BASE, PLAN, PIN, NOTE, ISSUE, LABEL]
ROOT = "Silmaril.SSA.KrishnaswamiForwardS4"
PROOFS = "Silmaril.Proofs.SSA.KrishnaswamiForwardS4"
VERSION = "SSA.V79f482db"
INDEXED = "SSA.V85664de6"
SOUND = "Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLazyFwd.Defs"
HISTORY = [*forward.HISTORY, DOC / "unif-forward-names.tsv", DOC / "liberal-sound-names.tsv"]
START, S4 = "PoolLazyFwdStart", "PoolLazyS4"
DEPS = {
    FWD: [SOUND],
    START: [ROOT + ".Thread.PoolLazyFwd.Shared.Defs"],
    S4: [ROOT + ".Thread.PoolLazyFwd.Shared.Defs", forward.ROOT + ".Thread.PoolSidesPE.Thms",
         forward.ROOT + ".Thread.PoolTight.Thms", "Silmaril.SSA.Krishnaswami.Thread.PoolNomBeside.Thms",
         "Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Thms"],
}
CHANGED = {"FwdAt", "CopyKept", "FwdStartOk", "FwdStepOk", "FwdMoveOk"}


LABELLED = {"FwdMoveOk", "FwdMoveTo", "FwdMoveThrOk", "FwdMoveEnvOk",
            "FwdMoveContOk", "fwdMoveOk_of", "FwdRunOk"}


def shared(stem, name):
    return stem == FWD and name.removeprefix(POOL).split(".")[0] not in CHANGED | LABELLED


def inventory(inputs, indexed=False):
    old = {s: p for names in HISTORY for line in names.read_text().splitlines()[1:]
           for _, s, p, _ in [line.split("\t")]}
    for stem, n, _, kind in forward.inventory(inputs):
        ver = INDEXED if indexed and n.removeprefix(POOL) in LABELLED else VERSION
        p = old[n] if shared(stem, n) else ver + "." + n.removeprefix("SSA.")
        yield stem, n, p, kind
        if n == POOL + "TakeChain":
            for suffix, tag in [("nil", "ctor"), ("cons", "ctor"), ("rec", "rec"),
                                ("recOn", "helper"), ("casesOn", "helper"), ("below", "inductive"),
                                ("below.nil", "ctor"), ("below.cons", "ctor"), ("below.rec", "rec"),
                                ("below.casesOn", "helper"), ("brecOn", "derived")]:
                yield stem, n + "." + suffix, p + "." + suffix, tag


def adapt(text):
    text = text.replace("((E.liberal M sem F).beside M sem fun x => F x.env).tight",
                        "Env.tight (SSA.Pool.Env.beside M sem (E.liberal M sem F) fun x => F x.env)")
    return forward.adapt(text)


def split(inputs, previous, latest):
    def reused(src):
        return {n: (k, ctx, body) for n, k, ctx, _, body in cmds(src) if shared(FWD, n)}

    if reused(previous) != reused(inputs[FWD]):
        raise ValueError("Changed declaration under a shared name")
    def same(src):
        return {n: (k, ctx, b) for n, k, ctx, _, b in cmds(src) if n.removeprefix(POOL) not in LABELLED}

    if same(inputs[FWD]) != same(latest):
        raise ValueError("Unexpected change outside the move obligations")
    recent = {**inputs, FWD: latest}
    files = {}
    for stem, indexed in [(FWD, False), (START, False), (S4, False), (FWD, True), (S4, True)]:
        defs, common, headers, bodies = [], [], [], []
        for full, kind, ctx, mods, text in cmds((recent if indexed else inputs)[stem]):
            if shared(stem, full):
                continue
            n = full.removeprefix(POOL)
            if indexed and n not in LABELLED:
                continue
            if n == "FwdStartOk":
                mods = [m.replace("A proposition: it is not proved.",
                                  "See `fwdStartOk` in `PoolLazyFwdStart` for the proof.") for m in mods]
            if kind == "theorem":
                headers.append((ctx, "\n".join([*mods, adapt(statement(text, n))])))
                bodies.append((ctx, adapt(re.sub("^theorem " + re.escape(n), "theorem proof_" + n, text))))
            else:
                dest = defs if n in LABELLED else common
                dest.append((ctx, "\n".join([*mods, adapt(text)])))

        def emit(module, deps, items, *, exposed=False, imp=None):
            credit = f"/- Neel Krishnaswami · ssa-v2 · {path(stem)}\n   Revision {LABEL if indexed else PIN}. See NOTICES/KrishnaswamiSSA. -/"
            uses = ["public import " + d for d in deps] + (["import " + imp] if imp else [])
            parts = ["module", "\n".join(uses), credit]
            if items:
                ns = (INDEXED if indexed else VERSION) + ".SC.Pool"
                opens = ["open _root_.SSA.Pool Nom SepAlg",
                         "open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)",
                         "open _root_.SSA.V710257e1.SC.Pool",
                         "open _root_.SSA.Vc314fd3e.SC.Pool hiding FwdAt CopyKept FwdStartOk FwdStepOk FwdMoveOk",
                         "open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)",
                         "open scoped Pointwise ProdAlg"]
                if indexed:
                    opens.append("open _root_.SSA.V79f482db.SC.Pool (FwdAt CopyKept FwdStepOk)")
                    if stem == S4:
                        opens.append("open _root_.SSA.V79f482db.SC.Pool (StageOk GivenChainOk)")
                parts += [("@[expose] " if exposed else "") + "public section", "universe u",
                          "namespace " + ns, "\n".join(opens), render(items), "end " + ns]
            files[Path(module.replace(".", "/") + ".lean")] = (
                "\n".join(line.rstrip() for line in "\n\n".join(parts).splitlines()) + "\n").encode()

        group = ".Labelled." if indexed else ".Thread."
        header = ROOT + group + stem
        private = PROOFS + group + stem
        scope = ROOT + ".Thread." + stem + ".Shared.Defs"
        deps = DEPS[stem]
        if common:
            emit(scope, deps, common, exposed=True)
        if defs:
            deps = [scope]
            if stem == S4:
                deps.append(ROOT + group + FWD + ".Thms")
            emit(header + ".Defs", deps, defs, exposed=True)
            deps = [header + ".Defs"]
        if bodies:
            emit(private, deps, bodies)
        emit(header + ".Thms", deps, headers, imp=private if bodies else None)
    return files, table(list(inventory(inputs))), table(list(inventory(recent, indexed=True)))
