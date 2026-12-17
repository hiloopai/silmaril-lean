"""Select the private dependencies of Neel Krishnaswami's revised backward cases."""

from itertools import groupby
import re
from pathlib import Path
import product as h

# Dependencies of the six proofs in the original Lean 4.34 environment.
OMIT = {
    "PoolLazyBackInvEnv": {"cells_emp", "ojoin_ne_none_right"},
    "PoolLazyBackInvThr": {"own_ojoin_none'", "tok_W1"},
    "PoolLazyBackOk": {"back_step_tact", "bk_live_seq", "bk_seq", "bk_tr_live",
                       "bk_tr_step_ok", "move_not_cont", "shownAt_of_move"},
}
EDITS = {
    "PoolLazyBackCase": [("Move sem σ g l σ₁ g₁ → Fits sem σ₁ g₁ → Disjoint",
                          "Move sem σ g l σ₁ g₁ → Disjoint")],
    "PoolLazyBackInvEnv": [("hmv hfits hB hout", "hmv hB hout")],
    "PoolLazyBackInvThr": [("hmv hfit₁ hBD", "hmv hBD")],
    "PoolLazyBackPub": [("intro hInv hσD hyD hF hconf _ hmv _ _ _ _ _ _",
                         "intro hInv hσD hyD hF hconf _ hmv _ _ _ _ _")],
    "PoolLazyBackOk": [("intro _ _ _ _ _ _ hmove _ _ hout", "intro _ _ _ _ _ _ hmove _ hout"),
                        ("hmove hfits hd hout hout'", "hmove hd hout hout'")],
}

def edit(stem, body):
    for a, b in EDITS[stem]:
        body = body.replace(a, b)
    return body


def render(items):
    pieces = []
    for ctx, group in groupby(items, key=lambda v: v[0]):
        declarations = [s for _, s in group]
        pieces.extend(["section", *ctx, *declarations, "end"] if ctx else declarations)
    return "\n\n".join(pieces)


def declarations(src, stem):
    _, marker, body = src.partition("namespace SSA.Ve2a996fe.SC.Pool\n")
    if not marker:
        return
    for n, k, ctx, mods, b in h.step.chain.cmds("namespace SSA.SC.Pool\n" + body):
        loc = n.removeprefix(h.step.POOL).removeprefix("proof_")
        if k.startswith("private "):
            if loc in OMIT.get(stem, ()):
                continue
        elif h.edition(stem, loc, h.HEAP) != h.HEAP:
            continue
        if stem == "PoolLazyBackOk":
            b = b.replace("h1.ok", "BackRestAt.ok h1")
            b = re.sub(r"(\(back_env_E [^()]+\))\.ok", r"BackRestAt.ok \1", b)
            b = b.replace("(back_pub_at H hP hhid).ok", "BackStayAt.ok (back_pub_at H hP hhid)")
        yield ctx, "\n".join([*mods, edit(stem, b)])


def modules(inputs, previous, base):
    files = {}
    for stem in h.BACK:
        old = {n: b for n, _, _, _, b in h.step.chain.cmds(previous[stem])}
        for n, _, _, _, b in h.step.chain.cmds(inputs[stem]):
            if b != old[n] and edit(stem, old[n]) != b:
                raise ValueError(f"Unexpected author edit: {n}")
        defs = stem == "PoolLazyBackCase"
        for area in ("Defs" if defs else "Proofs", "Thms"):
            pre = Path("Silmaril/Proofs/SSA" if area == "Proofs" else "Silmaril/SSA")
            rel = Path("Thread", stem + ".lean") if area == "Proofs" else Path("Thread", stem, area + ".lean")
            target = pre / "KrishnaswamiForwardHeap" / rel
            src = (base / pre / "KrishnaswamiFreeShown" / rel).read_text()
            items = list(declarations(src, stem))
            deps = [h.E + stem + ".Thms"]
            if not defs:
                deps.append(h.T + "PoolLazyBackCase.Thms")
            if stem == "PoolLazyBackOk":
                deps.extend(h.T + k + ".Thms" for k in ("PoolLazyBackInvThr", "PoolLazyBackInvEnv", "PoolLazyBackPub"))
            if defs and area == "Thms":
                deps = [h.T + stem + ".Defs"]
            uses = ["public import " + k for k in deps]
            if area == "Thms" and not defs:
                uses.append("import " + h.PROOFS + ".Thread." + stem)
            credit = (f"/- Neel Krishnaswami · ssa-v2 · {h.step.path(stem)}\n"
                      f"   Revision {h.HEAP}. See NOTICES/KrishnaswamiSSA. -/")
            parts = ["module", "\n".join(uses), credit]
            if items:
                ns = "SSA.V30ccd958.SC.Pool"
                opens = re.findall(r"^open .*", src, re.M) + ["open _root_.SSA.Ve2a996fe.SC.Pool"]
                parts.extend([("@[expose] " if defs else "") + "public section", "universe u",
                              "namespace " + ns, "\n".join(opens), render(items), "end " + ns])
            files[target] = ("\n\n".join(parts) + "\n").encode()
    return files
