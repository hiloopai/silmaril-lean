"""Adapt Neel Krishnaswami's frame and S4 invariant modules at cf4d4394."""

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "forward-chain"))
from chain import DOC, POOL, cmds, path, render, statement, table, proof_name, s4

BASE = "30ccd958f37d44b101d9d423e986ba6e81917c83"
NOTE = "5dec20329fb35879f1a7e9ad105a125acb40e071"
PIN = "cf4d43945702a529c117269f94400e52b738a116"
PINS = [BASE, NOTE, PIN]
ROOT = "Silmaril.SSA.KrishnaswamiStageInvariant"
PROOFS = "Silmaril.Proofs.SSA.KrishnaswamiStageInvariant"
NS = "SSA.Vcf4d4394.SC.Pool"
FRAME, INV = "PoolLazyS4Frame", "PoolLazyS4Inv"
STEMS = (FRAME, INV)
DEPS = {
    FRAME: ["Silmaril.SSA.KrishnaswamiForwardS4.Thread.PoolLazyS4.Shared.Defs"],
    INV: [ROOT + ".Thread.PoolLazyS4Frame.Thms",
          "Silmaril.SSA.KrishnaswamiPoolColours.Thread.PoolColours.Thms",
          "Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyS4.Thms",
          "Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdStart.Thms"],
}
OPENS = [
    "open _root_.SSA.SC.Pool (LibSt Rd Colours RStart Rounds)",
    "open _root_.SSA.Ve2a996fe.SC.Pool (LzSt BkGh tkn SafeActs Env.lazyOf PreStart)",
    "open _root_.SSA.Vc314fd3e.SC.Pool (FwdHyp PEHyp RoundPool sdSys Env.goOn Env.tight_move)",
    "open _root_.SSA.Ve4af7af9.SC.Pool (TakesOut)",
    "open _root_.SSA.V79f482db.SC.Pool (GivenChainOk StageOk sdDark CopyKept Env.roundEnv)",
    "open _root_.SSA.V0ec8184a.SC.Pool (FwdAt FwdStepOk fwdStartOk FwdMoveOk FwdRunOk)",
]


def adapt(s):
    s = s.replace("(Env.roundEnv M sem E F).liberal M sem",
                  "SSA.SC.Pool.Env.liberal M sem (Env.roundEnv M sem E F)")
    s = s.replace("hNb.tight", "(SSA.Vc314fd3e.SC.Pool.Env.Named.tight hNb)")
    return s.replace("o.noFree", "(SSA.Vc314fd3e.SC.Pool.LibSt.noFree o)")


def inventory(inputs):
    for stem, n, _, k in s4.forward.inventory(inputs):
        p = NS + "." + n.removeprefix(POOL)
        yield stem, n, p, k.removeprefix("noncomputable ")
        if n == POOL + "RawChain":
            for suffix, tag in [("nil", "ctor"), ("cons", "ctor"), ("rec", "rec"),
                                ("recOn", "def"), ("casesOn", "def"), ("below", "inductive"),
                                ("below.nil", "ctor"), ("below.cons", "ctor"), ("below.rec", "rec"),
                                ("below.casesOn", "def"), ("brecOn", "derived")]:
                yield stem, n + "." + suffix, p + "." + suffix, tag


def split(inputs):
    files = {}
    for stem in STEMS:
        defs, hdr, bodies, prev = [], [], [], {}
        for name, kind, ctx, mods, body in cmds(inputs[stem]):
            n = name.removeprefix(POOL)
            if kind == "theorem":
                hdr.append((ctx, "\n".join([*mods, adapt(statement(body, n))])))
                prev[n] = proof_name(n)
            if kind in ("theorem", "private theorem"):
                for old, new in prev.items():
                    body = re.sub(r"(?<![\w.])" + re.escape(old) + r"(?![\w'])", new, body)
                if kind == "private theorem":
                    head, arg = body.split(" {σ", 1)
                    vars = ctx[0].removeprefix("variable ").removesuffix(" {M : Machine 𝔸 S W}")
                    body = head + "\n  " + vars + "\n    {σ" + arg
                    ctx = ()
                bodies.append((ctx, adapt(body)))
            else:
                defs.append((ctx, "\n".join([*mods, adapt(body)])))
        shared = ["open _root_.SSA.Pool Nom SepAlg", "open scoped Pointwise ProdAlg"]
        shared += ["open _root_.SSA.V79f482db.SC.Pool (IsTake TakeChain)"] if stem == FRAME else OPENS
        suffix = ".Thread." + stem
        head, impl = ROOT + suffix, PROOFS + suffix

        def emit(mod, deps, content, *, expose=False, proofs=None):
            imports = ["public import " + k for k in deps]
            if proofs:
                imports.append("import " + proofs)
            credit = f"/- Neel Krishnaswami · ssa-v2 · {path(stem)}\n   Revision {PIN}. See NOTICES/KrishnaswamiSSA. -/"
            parts = ["module", "\n".join(imports), credit, ("@[expose] " if expose else "") + "public section",
                     "universe u", "namespace " + NS, "\n".join(shared), render(content), "end " + NS]
            files[Path(mod.replace(".", "/") + ".lean")] = ("\n\n".join(parts) + "\n").encode()
        emit(head + ".Defs", DEPS[stem], defs, expose=True)
        emit(impl, [head + ".Defs"], bodies)
        emit(head + ".Thms", [head + ".Defs"], hdr, proofs=impl)
    return files, table(list(inventory(inputs)))
