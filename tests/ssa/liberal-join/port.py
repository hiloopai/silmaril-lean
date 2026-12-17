"""Adapt Neel Krishnaswami's SC pool and generic live-run modules at 6807f849."""

from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "lazy-back-ok"))
import generate as earlier
from generate import DOC, POOL, cmds, proof_name, render

BASE = "2e3b0cdc4620ec7283cf76181cbfd911a16b7d46"
MID = "dd41cec8a03d018d53a21f7d05d5f870e5e3cc3f"
PIN = "6807f84994b3fcea242231f64cc8f6ebc6d1246e"
ROOT = "Silmaril.SSA.KrishnaswamiLiberalJoin"
PROOFS = "Silmaril.Proofs.SSA.KrishnaswamiLiberalJoin"
VERSION = "SSA.V6807f849"
PRIOR = "Silmaril.SSA.KrishnaswamiLazyBackStart.Thms"
HISTORY = [DOC / f"pool-lazy-back-{key}-names.tsv" for key in ("ok", "start")]
INDIRECT = {"PoolLazyBackLem", "PoolLazyBackCase", "PoolLazyBackHeap", "PoolLazyBackOk", "PoolLazyBackRun"}


def history():
    return {s: (m, n, k) for p in HISTORY for line in p.read_text().splitlines()[1:]
            for m, s, n, k in [line.split("\t")]}


def topic(stem):
    return ("Run." if stem == "SysLive" else "Thread.") + stem


def path(stem):
    return "lean/SSA/" + ("Generic/Machine/Run/" if stem == "SysLive" else "SC/Thread/") + stem + ".lean"


def fresh(stem, n):
    if stem == "PoolLazyBack":
        return n.startswith("BackInv") or n in {"LzBack", "LzBack.iff", "BackStepOk", "BackMoveOk"}
    if stem == "PoolLazyBackCase":
        return n in {"BackStepAt", "BackRestAt", "BackInvRestAt"}
    if stem == "PoolLazyBackLem":
        return n.startswith("LzBack.")
    if stem == "PoolLazyBackHeap":
        return n.startswith("heap_") or n in {"back_heap_eq", "LIx.toR", "RIx.toL"}
    if stem == "PoolLazyBackRun":
        return n in {"backInv_of_seq", "back_inf_of"}
    if stem == "PoolLazyBackStart":
        return n != "BackStart"
    return stem != "PoolLiberalJoin"


def table(rows):
    head = "module\tsource_name\tpublic_name\tkind\n"
    return (head + "".join("\t".join(row) + "\n" for row in sorted(rows))).encode()


def inventory(inputs):
    old = history()
    entries = []
    for stem, src in inputs.items():
        for full, kind, _, _, body in cmds(src):
            if kind.startswith("private "):
                continue
            if not fresh(stem, full.removeprefix(POOL)):
                entries.append((stem, full, old[full][1], kind))
                continue
            dest = VERSION + "." + full.removeprefix("SSA.")
            entries.append((stem, full, dest, kind))
            if kind == "structure":
                fields = [(k, "projection") for k in re.findall(r"^  ([\w']+) :", body, re.M)]
                fields += [("mk", "ctor"), ("rec", "rec")]
                fields += [(k, "helper") for k in ("casesOn", "recOn", "mk._flat_ctor")]
                entries += [(stem, full + "." + k, dest + "." + k, tag) for k, tag in fields]
    if len(entries) != len({row[1] for row in entries}):
        raise ValueError("Duplicate public name")
    return entries


def intermediate(rows):
    """Use the original invariant and earlier owners for the dd41cec8 export."""
    old = history()
    for stem, n, pos, kind in rows:
        if n in old:
            pos = old[n][1]
        elif n.startswith(POOL + "BackInv.") and kind == "helper":
            pos = old[POOL + "BackInv"][1] + n.removeprefix(POOL + "BackInv")
        elif n.removeprefix(POOL) in {"BackInv.fix_own", "BackInv.park_sub", "target_supports"}:
            pos = pos.replace(VERSION, "SSA.Vdd41cec8")
        yield stem, n, pos, kind


def statement(s, n):
    # A few short proofs start on the same line as the statement.
    depth = 0
    for i, ch in enumerate(s):
        if ch in "[({⟨":
            depth += 1
        elif ch in "])}⟩":
            depth -= 1
        if not depth and (s.startswith(" := ", i) or s.startswith(" :=\n", i)):
            return earlier.theorem(s[:i] + " := by", n)
    return earlier.theorem(s, n)


def adapt(stem, n, text):
    if stem == "SysLive":
        text = text.replace("S.live", "(SSA.V6807f849.Sys.live S)")
        text = text.replace("(hr i).live", "(Reach.proof_live (hr i))")
        text = re.sub(r"\b(hr|h1|h3)\.live\b", r"(Reach.proof_live \1)", text)
    if stem == "PoolLazyBackStart":
        text = text.replace("hLib.stMrg", "(BackLib.stMrg hLib)")
        text = text.replace("hS.inv H", "BackStart.proof_inv H hS")
        text = text.replace("hS.target H", "BackStart.proof_target H hS")
    if stem == "PoolLazyBackShared" and n == "TAct.tokEq":
        text = text.replace(").symm", ").proof_symm").replace(".trans", ".proof_trans")
    if stem == "PoolLiberalJoinOk":
        if n == "Spl.part_of":
            text = text.replace("Spl.proof_part_of hpool htok hlk hth hout",
                                "Spl.proof_part_of (@hpool) (@htok) (@hlk) (@hth) (@hout)")
        text = text.replace("  part_of h.", "  Spl.proof_part_of h.")
        text = re.sub(r"\b(h|hspl)\.(core_eq|core_disj|part_left|part_right|core_iff|prod_iff)\b",
                      r"\1.proof_\2", text)
        text = re.sub(r"(hm|hR.tbl)\.(th_of|lk_of|thIns|lkIns|thDel|lkDel)\b", r"\1.proof_\2", text)
        if n == "Step.carryMg":
            text = re.sub(r"(hR|\))\.(setThr|dropThr|putOut|setRest|dropTok|setTok|withTbl)\b",
                          r"\1.proof_\2", text)
        text = re.sub(r"\b(h|hb)\.mg\.(spl|mgRel)\b", r"(LibMg.proof_\2 \1.mg)", text)
        text = re.sub(r"h\.(lk|th|pool|out|tok)\.supports", r"(Mix.proof_supports h.\1)", text)
        for old, new in [("hact.mg", "(TAct.proof_mg hact)"), ("hact.dom_sub", "(TAct.proof_dom_sub hact)"),
                         ("hspl.supports", "hspl.proof_supports"), ("hb.whole", "(LibJoin.proof_whole hb)"),
                         ("hst.carryMg", "(Step.proof_carryMg hst)"), ("hst.learnt hI", "(Step.proof_learnt hI hst)"),
                         ("hst.doms", "(Step.proof_doms hst)"), ("hR'.libMg", "hR'.proof_libMg")]:
            text = text.replace(old, new)
    if stem.startswith("PoolLazyBack") and stem != "PoolLazyBackShared":
        text = re.sub(r"\b(l|lb)\.TouchesLk", r"(Lbl.TouchesLk \1)", text)
        text = re.sub(r"\b(hact|hS|h1|hactσ)\.(ent_mem|tbl_eq|strip|tokEq|lift|th_ent_mem|th_ent_none|val_ne)\b", r"(TAct.\2 \1)", text)
        text = re.sub(r"\(TAct.tokEq (\w+)\) \(m :=", r"TAct.tokEq \1 (m :=", text)
        text = text.replace("(hn.bind ", "(NodeOf.bind hn ")
        text = text.replace("(TAct.lift hact) (T₂ :=", "TAct.lift hact (T₂ :=")
        text = text.replace("(TAct.val_ne hS) (m :=", "TAct.val_ne hS (m :=")
        text = text.replace("hact₂.prodAt (σ :=", "TAct.prodAt hact₂ (σ :=")
        text = text.replace("hSA.retable (T₂ :=", "TAct.retable hSA (T₂ :=")
    return text


def imports(stem, source, inputs):
    if stem == "SysLive":
        return ["Silmaril.SSA.KrishnaswamiUnifPrefix.Run.SysSeqReach.Thms"]
    if stem == "PoolLazyBack":
        return [PRIOR]
    if stem == "PoolLiberalJoinOk":
        return [ROOT + ".Thread.PoolLazyBack.Defs",
                "Silmaril.SSA.KrishnaswamiRenameRun.Thread.PoolRenameRun.Thms"]
    deps = re.findall(r"^import SSA\.SC\.Thread\.(PoolLazy\w*)$", source, re.M)
    deps = ["PoolLazyBackHeap" if x == "PoolLazyBackAux" else x for x in deps]
    return [ROOT + "." + topic(x) + ".Thms" for x in deps if x in inputs]


def explicit(ctx, mods, text):
    """Move inherited variables into a proof's binders, preserving their order.

    Public section parameters can be unused in the proof. Explicit instance
    binders preserve the type without suppressing the unused-variable linter.
    """
    signature = re.split(r" :=(?: by)?\n| := by\b", text, 1)[0]
    signature = signature.split("∀ g₀ X Y,", 1)[0]  # locally bound in BackLib.split
    parts = []
    for decl in ctx:
        for match in re.finditer(r"\{([\w' ]+) : ((?:[^{}]|\{[^{}]+\})+)\}|\[([^]]+)\]", decl):
            keys, ty, inst = match.groups()
            if keys:
                parts.extend((k, ty) for k in keys.split())
            else:
                parts.append(("", inst))
    symbols = {k for k, _ in parts if k}
    local = {n for group in re.findall(r"[{(]([\w' ]+) :", signature) for n in group.split()}
    used = (symbols & set(re.findall(r"[\w']+", signature))) - local
    for k, ty in reversed(parts):
        if k in used:
            used.update(symbols & set(re.findall(r"[\w']+", ty)))
    omitted = " ".join(mods)
    binders = []
    for k, ty in parts:
        if k and k in used:
            binders.append(f"{{{k} : {ty}}}")
        if not k and f"[{ty}]" not in omitted and symbols & set(re.findall(r"[\w']+", ty)) <= used:
            binders.append(f"[{ty}]")
    _, name, body = text.split(" ", 2)
    lines = ["theorem " + name]
    for binder in binders:
        if len(lines[-1]) + len(binder) > 100:
            lines.append("   ")
        lines[-1] += " " + binder
    return "\n".join(lines) + "\n    " + body


def proof(stem, n, ctx, mods, text, unused):
    spec, args = unused.get((stem, n), ("-", "-"))
    if spec != "-" and not text.startswith("private "):
        text = explicit(ctx, mods, text)
        ctx, mods = (), []
        unused[stem, n] = "-", args
    if n == "own_node" and spec == "[Nominal 𝔸 Z]":
        ctx = tuple(s.replace(" [Nominal 𝔸 Z]", "") for s in ctx)
        text = text.replace("theorem own_node ", "theorem own_node [Nominal 𝔸 Z] ")
        unused[stem, n] = "-", args
    return earlier.tidy(stem, n, ctx, mods, text, unused)


def split(inputs):
    entries = inventory(inputs)
    # Earlier headers own the observer, target relation, hypothesis structure and entry.
    # Re-export their names alongside this edition's invariant and theorems.
    moved = {s for _, s, t, _ in entries if t.startswith(VERSION + ".")}
    links = earlier.exports((s, t) for s, (_, t, k) in history().items()
                            if s not in moved and k not in {"helper", "projection", "rec", "derived"})
    unused = {}
    for line in Path(__file__).with_name("parameters.tsv").read_text().splitlines()[1:]:
        stem, name, omit, args = line.split("\t")
        unused[stem, name] = omit, args
    files = {}
    for stem, src in sorted(inputs.items()):
        if stem == "PoolLiberalJoin":
            continue
        scope = "Sys" if stem == "SysLive" else "SC.Pool"
        ns = VERSION + "." + scope
        defs, headers, bodies = [], [], []
        prev = {}
        for full, kind, ctx, mods, text in cmds(src):
            n = full.removeprefix("SSA." + scope + ".")
            if not kind.startswith("private ") and not fresh(stem, n):
                continue
            if kind == "theorem":
                text = re.sub(r"^theorem \S+", "theorem " + n, text, count=1)
                headers.append((ctx, "\n".join([*mods, adapt(stem, n, statement(text, n))])))
                prev[n] = proof_name(n)
            if kind == "theorem" or kind.startswith("private "):
                for before, after in prev.items():
                    text = re.sub(r"(?<![\w.])" + re.escape(before) + r"(?![\w'])", after, text)
                mods = [m for m in mods if not m.startswith("/--")]
                text = adapt(stem, n, text)
                bodies.append(proof(stem, n, ctx, mods, text, unused))
            else:
                defs.append((ctx, "\n".join([*mods, adapt(stem, n, text)])))

        def emit(mod, deps, items, *, exposed=False, imp=None, aliases=""):
            title = f"/- Neel Krishnaswami · ssa-v2 · {path(stem)}\n   Revision {PIN}. See NOTICES/KrishnaswamiSSA. -/"
            uses = ["public import " + d for d in deps] + (["import " + imp] if imp else [])
            parts = ["module", "\n".join(uses), title]
            if items or aliases:
                parts += [("@[expose] " if exposed else "") + "public section"]
                if stem == "SysLive":
                    parts += ["namespace " + ns, "open _root_.SSA.Sys"]
                else:
                    parts += ["universe u", "namespace " + ns, "open _root_.SSA.Pool Nom SepAlg\n"
                              "open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul "
                              "stripTok stripTok_empty stripTok_smul)\nopen scoped Pointwise ProdAlg"]
                    if stem.startswith("PoolLazyBackInv") or stem == "PoolLazyBackShared":
                        parts += ["open _root_.SSA.SC.Pool (tk tk_join tk_hdl tk_cell tk_runTok tk_emp "
                                  "tk_eq_of_snd tk_subset_left tk_subset_right tk_subset_supp tk_subset_supp_part)"]
                parts += [aliases, render(items)]
                if stem == "PoolLazyBackShared" and exposed:
                    parts += ["-- Generate the equations once, in the module that owns the matches.\n"
                              "attribute [local simp] Lbl.gv Lbl.isLk Lbl.TouchesLk Lbl.takes"]
                parts += ["end " + ns]
            out = "\n\n".join(p for p in parts if p)
            files[Path(mod.replace(".", "/") + ".lean")] = ("\n".join(l.rstrip() for l in out.splitlines()) + "\n").encode()

        header, private = (r + "." + topic(stem) for r in (ROOT, PROOFS))
        deps = imports(stem, src, inputs)
        if defs:
            emit(header + ".Defs", deps, defs, exposed=True, aliases=links if stem == "PoolLazyBack" else "")
            deps = [header + ".Defs"]
        if bodies:
            emit(private, deps, bodies)
        emit(header + ".Thms", deps, headers, imp=private if bodies else None)
    if unused:
        raise ValueError(f"Unknown unused parameters: {list(unused)}")
    return files, table(entries)
