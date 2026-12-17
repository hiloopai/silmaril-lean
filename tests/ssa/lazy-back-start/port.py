"""Split Neel Krishnaswami's three additive SC modules at 2e3b0cdc."""

from pathlib import Path
import re
import sys

# Use the same command parser and theorem forwarding convention as 292a0645.
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "lazy-back-ok"))
from generate import DOC, PIN as BASE, POOL, cmds, proof_name, render, theorem

PIN = "2e3b0cdc4620ec7283cf76181cbfd911a16b7d46"
ROOT = "Silmaril.SSA.KrishnaswamiLazyBackStart"
PROOFS = "Silmaril.Proofs.SSA.KrishnaswamiLazyBackStart"
VERSION = "SSA.V2e3b0cdc.SC.Pool"
DEP = {
    "PoolLazyBackStart": "Silmaril.SSA.KrishnaswamiLazyBackOk.Thms",
    "PoolLazyPre": "Silmaril.SSA.KrishnaswamiLazyBackOk.Thread.PoolLazyBack.Thms",
    "PoolLiberalJoin": "Silmaril.SSA.KrishnaswamiPoolLiberal.Thread.PoolLiberal.Thms",
}


def split(inputs):
    if set(inputs) != set(DEP):
        raise ValueError("Expected exactly the three new source modules")
    files, names = {}, []
    for stem, dep in DEP.items():
        statements, defs, bodies = [], [], []
        for full, kind, ctx, mods, text in cmds(inputs[stem]):
            n = full.removeprefix(POOL)
            if n == full:
                raise ValueError(f"Wrong namespace: {full}")
            if not kind.startswith("private "):
                entries = [(n, kind)]
                if kind == "structure":
                    entries.extend([(n + ".mk", "ctor"), (n + ".rec", "rec")])
                    entries.extend((n + "." + k, "helper") for k in ("casesOn", "recOn", "mk._flat_ctor"))
                    entries.extend((n + "." + field, "projection")
                                   for field in re.findall(r"^  ([\w']+) :", text, re.M))
                names.extend((stem, POOL + k, VERSION + "." + k, tag) for k, tag in entries)
                if kind == "theorem":
                    statements.append((ctx, "\n".join([*mods, theorem(text, n)])))
                    text = text.replace("theorem " + n + " ", "theorem " + proof_name(n) + " ", 1)
                    text = text.replace("hS.inv H", "hS.proof_inv H").replace("hS.target H", "hS.proof_target H")
                else:
                    defs.append((ctx, "\n".join([*mods, text])))
                    continue
            bodies.append((ctx, "\n".join([m for m in mods if not m.startswith("/--")] + [text])))

        def emit(mod, imports, items, expose=False):
            title = (f"/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/{stem}.lean\n"
                     f"   Revision {PIN}. See NOTICES/KrishnaswamiSSA. -/")
            code = ["module", imports, title]
            if items:
                opens = "open _root_.SSA.Pool Nom SepAlg\nopen _root_.SSA.SC.Pool (LibSt stripTok)"
                if stem != "PoolLiberalJoin":
                    opens += "\nopen _root_.SSA.SC.Pool (markHeld markHeld_empty stripTok_empty)"
                    opens += "\nopen _root_.SSA.V292a0645.SC.Pool"
                body = render(items)
                body = body.replace("LzSt.mk.injEq", "_root_.SSA.V2a3fbcd1.SC.Pool.LzSt.mk.injEq")
                code.extend([("@[expose] " if expose else "") + "public section", "universe u",
                             "namespace " + VERSION, opens + "\nopen scoped Pointwise ProdAlg",
                             body, "end " + VERSION])
            files[Path(mod.replace(".", "/") + ".lean")] = ("\n\n".join(code) + "\n").encode()

        header = f"{ROOT}.Thread.{stem}"
        private = f"{PROOFS}.Thread.{stem}"
        imports = "public import " + dep
        if defs:
            emit(header + ".Defs", imports, defs, expose=True)
            imports = "public import " + header + ".Defs"
        if bodies:
            emit(private, imports, bodies)
            imports += "\nimport " + private
        emit(header + ".Thms", imports, statements)
    names.sort()
    table = "module\tsource_name\tpublic_name\tkind\n" + "".join("\t".join(row) + "\n" for row in names)
    return files, table.encode()
