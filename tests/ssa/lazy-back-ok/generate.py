"""Split the pinned SC declarations by Neel Krishnaswami into Silmaril modules.

Inputs are the source texts named in the inventory. This adapter is specific
to their command layout. The compiler audit independently checks the split.
"""

from collections import defaultdict
from pathlib import Path
import re

PIN = "292a06459da26711d8b4d83684745d756f962404"
BASE = "4648594c6300d96144a76f874f32d20dd76526cc"
DOC = Path("docs/ssa/ssa-v2")
TOPIC = "KrishnaswamiLazyBackOk"
ROOT = f"Silmaril.SSA.{TOPIC}"
PR = f"Silmaril.Proofs.SSA.{TOPIC}"
VER = "SSA.V292a0645.SC.Pool"
POOL = "SSA.SC.Pool."
DECL = re.compile(r"^((?:private )?(?:noncomputable )?(?:theorem|structure|inductive|def|instance|abbrev)) (\S+)")


def historical():
    rows = {}
    for part in ("back", "inv"):
        for line in (DOC / f"pool-lazy-{part}-names.tsv").read_text().splitlines()[1:]:
            stem, name, owner, kind = line.split("\t")
            if part == "inv" or stem == "PoolLazy":
                rows[name] = (stem, owner, kind)
    return rows


def new_owner(stem, n):
    """Select changed declarations and the two index maps with generated equations."""
    if stem == "PoolLazy":
        return n.startswith(("Env.", "LzThr")) or n == "rest_part_start"
    if stem == "PoolLazyBack":
        return n.startswith(("BackInv", "BackStep", "BackMove", "LzBack", "Env.", "BackHyp", "ShownAt"))
    if stem == "PoolLazyBackLem":
        return n.startswith("LzBack.")
    if stem == "PoolLazyBackHeap":
        return n.startswith("heap_") or n in {"back_heap_eq", "LIx.toR", "RIx.toL"}
    if stem == "PoolLazyProph":
        return n in {"PrAt.of_move", "rest_move_keeps", "lazy_move_made", "bk_tr_cases", "prAt_of_seq"}
    if stem == "PoolLazyBackRun":
        return n != "Sys.Inf.bk"
    if stem == "PoolLazyBackAux":
        return n == "supports_lzOf"
    return True


def blocks(text):
    # Top-level commands and standalone block comments in these sources
    # start in the first column. Docstrings precede the command they name.
    pending = []
    pattern = r"^/-.*?-/|^\S[^\n]*(?:\n(?!\S)[^\n]*)*"
    for m in re.finditer(pattern, text, re.M | re.S):
        s = m[0].rstrip()
        if s.startswith(("/--", "omit ")) or (s.startswith("variable ") and s.endswith(" in")):
            pending.append(s)
        elif not s.startswith(("/-", "--", "set_option linter.")):
            yield pending, s
            pending = []
    if pending:
        raise ValueError("Trailing modifiers")


def cmds(text):
    ns = []
    scopes = [[]]
    for mod, s in blocks(text):
        name = s.split()[0]
        if name in {"namespace", "section"}:
            ns.append(s.split()[1] if name == "namespace" else "")
            scopes.append([])
        elif name == "end":
            scopes.pop()
            ns.pop()
        elif name in {"variable", "include"}:
            scopes[-1].append(s)
        elif d := DECL.match(s):
            kind, n = d.groups()
            if n.startswith("["):
                n = "instSMulFinPermOfMulActionOfArgOfRetOfNominal"
            full = ".".join(filter(None, [*ns, n]))
            yield full, kind, tuple(v for a in scopes for v in a), mod, s
        elif name not in {"universe", "import", "open"}:
            raise ValueError(s[:80])
    if ns:
        raise ValueError("Unclosed namespace")


def proof_name(n):
    prefix, sep, local = n.rpartition(".")
    return prefix + sep + "proof_" + local


def theorem(sig, n):
    statement = re.split(r" (?:where|:=\s*(?:by\s*)?)$", sig, 1, flags=re.M)[0]
    if statement == sig:
        raise ValueError("Missing theorem body for " + n)
    args = []
    start = 0
    nesting = 0
    for i, char in enumerate(statement):
        if not nesting and char == ":":
            break
        if char in "[{(":
            if not nesting:
                start = i
            nesting += 1
        if char in ")}]":
            nesting -= 1
            if not nesting and statement[start] == "(":
                args.extend(statement[start + 1:i].split(":")[0].split())
    return statement + " :=\n  " + " ".join([proof_name(n), *args])


def adapt(text):
    text = re.sub(r"\bLbl 𝔸", "SSA.Pool.Lbl 𝔸", text)
    text = re.sub(r"\b([LR]Ix\.\w+\.inj)\b", r"_root_.SSA.V35c1ddb8.SC.Pool.\1", text)
    text = re.sub(r"\bBigJoin\.(transfer|add_emp|drop_emp)\b", r"SSA.V35c1ddb8.BigJoin.\1", text)
    text = re.sub(r"(?<![.\w])Env\.liberal\b", "SSA.SC.Pool.Env.liberal", text)
    for a, b in (("if_pos", "ite_eq_left"), ("if_neg", "ite_eq_right"),
                 ("if_true", "ite_true"), ("if_false", "ite_false")):
        text = re.sub(r"\b" + a + r"\b", b, text)
    # File-private extension methods must share the namespace of their argument
    # type so that Lean can resolve generalized field notation.
    for owner, keys in [("SSA.Pool", "TAct|EAct|NodeOf|Step|BStep|BsEnv"),
                        ("SSA.SC.Pool", "LbThr"), ("SSA.V35c1ddb8.SC.Pool", "BackLib(?=\\.(?:pool_dom|mrg))")]:
        text = re.sub(r"private theorem (" + keys + r")\.", rf"private theorem _root_.{owner}.\1.", text)
    text = text.replace("TokSame sem", "SSA.SC.Pool.TokSame sem")
    text = text.replace("Env 𝔸", "SSA.Pool.Env 𝔸")
    text = text.replace("(E.liberal M sem fun _ => False).lazy M sem",
                        "Env.lazy M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)")
    text = text.replace("(E.liberal M sem fun _ => False).rest M sem",
                        "Env.rest M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)")
    for k in ("rest", "lazy", "liberal"):
        prefix = "SSA.SC.Pool.Env." if k == "liberal" else "Env."
        text = text.replace(f"E.{k} M sem", prefix + k + " M sem E")
    for key in ("Named.late", "Conf.late", "Named.liberal"):
        text = text.replace("Env." + key, "SSA.SC.Pool.Env." + key)
    # These extension methods no longer sit in the namespace of the
    # unversioned label type.
    text = re.sub(r"\b(l|lb|l')\.(ent|gv|isLk|IsLk|takes|gives)\b", r"(Lbl.\2 \1)", text)
    text = re.sub(r"\(([^()\n]+)\)\.ent\b", r"(Lbl.ent (\1))", text)
    return text.replace("(π • l).isLk", "(Lbl.isLk (π • l))")


def render(items):
    scope = ()
    parts = []
    for ctx, s in items:
        if ctx != scope:
            if scope:
                parts.append("end")
            if ctx:
                parts.extend(["section", *ctx])
            scope = ctx
        parts.append(s)
    if scope:
        parts.append("end")
    return adapt("\n\n".join(parts))


def exports(pairs):
    groups = defaultdict(set)
    for n, p in pairs:
        prefix, _, k = n.removeprefix(POOL).rpartition(".")
        if not n.startswith(POOL) or p.startswith("SSA.SC.Pool."):
            continue
        groups[(prefix, p.rpartition(".")[0])].add(k)
    out = []
    for (prefix, owner), names in sorted(groups.items()):
        statement = f"export _root_.{owner} ({' '.join(sorted(names))})"
        out.append(f"namespace {prefix}\n{statement}\nend {prefix}" if prefix else statement)
    return "\n\n".join(out)


def imports(stem, text):
    out = [ROOT + ".Thread." + m + ".Thms" for m in
           re.findall(r"^import SSA\.SC\.Thread\.(PoolLazy\w*)$", text, re.M)]
    extras = {
        "PoolLazy": ["KrishnaswamiPoolLazyBack.Thread.PoolLazy.Thms"],
        "PoolLazyBack": ["KrishnaswamiPoolLazyInv.Thread.PoolLazyBack.Defs",
                         "KrishnaswamiTokNamed.Thread.PoolTokNamed.Thms",
                         "KrishnaswamiPoolSides.Thread.PoolSides.Thms"],
        "PoolLazyBackLem": ["KrishnaswamiPoolLazyInv.Thread.PoolLazyBackLem.Thms"],
        "PoolLazyBackHeap": ["KrishnaswamiPoolLazyInv.Thread.PoolLazyBackHeap.Thms"],
        "PoolLazyProph": ["KrishnaswamiPoolLazyInv.Thread.PoolLazyProph.Thms"],
        "PoolLazyBackAux": ["KrishnaswamiPoolLazyInv.Thms"],
        "PoolLazyBackRun": ["KrishnaswamiPoolLazyInv.Thread.PoolLazyBackRun.Thms"],
        "PoolLazyBackOwn": ["KrishnaswamiLawRuns.Thread.PoolLawDetach.Thms"],
    }
    return out + ["Silmaril.SSA." + m for m in extras.get(stem, [])]


def tidy(stem, n, ctx, mod, body, unused):
    """Silmaril keeps the pinned public parameters, even unused ones."""
    if n == "LzBackT.reheap":
        ctx = tuple(s.replace(" [Nominal 𝔸 Z]", "") for s in ctx[:-1])
        body = body.replace("proof_reheap ", "proof_reheap [Nominal 𝔸 Z] {M : Machine 𝔸 S W} ")
    omits, ignored = unused.pop((stem, n), ("-", "-"))
    if omits != "-":
        if not body.startswith("private "):
            raise ValueError(f"Cannot drop public parameters from {n}")
        mod.insert(0, f"omit {omits} in")
    if ignored != "-":
        for arg in ignored.split():
            if f"({arg} :" not in body:
                raise ValueError(f"Missing {arg} in {stem}.{n}")
            body = body.replace(f"({arg} :", f"(_{arg} :", 1)
            body = body.replace(f"clear {arg}\n", f"clear _{arg}\n")
    if n == "TAct.lift":
        body = re.sub(r", FMap.val_(insert|erase)_of_ne _ hm\]", "]", body)
    if n == "TAct.tbl_eq":
        body = re.sub(r", FMap.val_insert,\s*FMap.val_erase\]", "]", body)
    if n == "EntOk.congr":
        body = body.replace("first | trivial | rw", "first | rw").replace(", true_implies]", "]")
    if n == "sdiff_empty_of":
        body = body.replace("fun a ha", "fun _ ha")
    if n == "slots_lkIns":
        body = body.replace("simp [Cfg.withTbl, Tbl.lkIns] at hj ⊢ <;> exact hj", "simp_all [Cfg.withTbl, Tbl.lkIns]")
    if n.startswith("own_prod_"):
        body = body.replace("Function.update_apply, hk.2.", "hk.2.")
        body = body.replace("Function.update_apply, hta, Ne.symm hta", "Ne.symm hta")
    body = re.sub(r"\b(h\w+)\.given_nonempty\b", r"(LzBd.given_nonempty \1)", body)
    if n == "Tbl.graft":
        body = body.replace(".hdom]; try tauto)", ".hdom]); tauto")
    # Applying old match equations via simp would regenerate conflicting
    # theorem records under a shared label name. Reduce the concrete cases.
    body = re.sub(r"simp \[MvLbl\.made, Lbl\.made\] at (h\w+)",
                  r"exact (Finset.singleton_ne_empty _ \1).elim", body)
    body = body.replace("rw [hl0]; simp [MvLbl.made, Lbl.made]", "rw [hl0]; exact Finset.mem_singleton_self _")
    body = body.replace("simpa [MvLbl.made] using hmade", "exact hmade")
    body = re.sub(r"absurd (\w+) \(by simp \[Lbl\.plain\]\)", r"False.elim \1", body)
    body = body.replace("hg (by simp [MvLbl.given, Lbl.given])", "hg rfl")
    body = body.replace("(by simp [Lbl.new])", "(Finset.disjoint_empty_left _)")
    body = body.replace("simp [MvLbl.given] at hu", "exact (Finset.notMem_empty _ hu).elim")
    body = body.replace("cases l <;> simp_all [Lbl.given]",
                        "cases l <;> first | exact (Finset.notMem_empty _ hu).elim | simp")
    body = body.replace("cases lb <;> simp only [Lbl.new, Finset.notMem_empty, Finset.mem_singleton] at ha",
                        "cases lb <;> first | exact (Finset.notMem_empty _ ha).elim | "
                        "replace ha := Finset.mem_singleton.mp ha")
    body = body.replace("push_neg", "push Not")
    body = body.replace("hpark]; try rfl", "hpark]; rfl")
    body = body.replace("rwa [tkn_cell] at this ⊢", "rw [tkn_cell] at this ⊢; assumption")
    return ctx, "\n".join([*mod, body])


def generate(inputs):
    unused = {}
    for row in Path(__file__).with_name("parameters.tsv").read_text().splitlines()[1:]:
        part, n, omits, args = row.split("\t")
        key = ("PoolLazyBack" + part, n)
        if key in unused:
            raise ValueError(f"Duplicate parameter entry {key}")
        unused[key] = (omits, args)
    old = historical()
    sources = {}
    mapping = {}
    for stem, text in sorted(inputs.items()):
        pub = ROOT + ".Thread." + stem
        impl = PR + ".Thread." + stem
        defs, headers, bodies, retained = [], [], [], []
        previous = {}
        for full, kind, ctx, mod, s in cmds(text):
            n = full.removeprefix(POOL)
            if not kind.startswith("private "):
                if full in mapping:
                    raise ValueError(f"Duplicate public name {full}")
                fresh = new_owner(stem, n)
                if not fresh:
                    retained.append((full, old[full][1]))
                mapping[full] = (stem, VER + "." + n if fresh else old[full][1], kind)
                if not fresh:
                    continue
            if kind.startswith("private ") or kind == "theorem":
                short = [m for m in mod if not m.startswith("/--")]
                if kind == "theorem":
                    headers.append((ctx, "\n".join([*mod, theorem(s, n)])))
                    previous[n] = proof_name(n)
                for name, target in previous.items():
                    s = re.sub(r"(?<![\w.])" + re.escape(name) + r"(?![\w'])", target, s)
                if stem == "PoolLazy":
                    s = re.sub(r"hb\.(smul|known|made_eq|made|grow)\b", r"hb.proof_\1", s)
                bodies.append(tidy(stem, n, ctx, short, s, unused))
            else:
                defs.append((ctx, "\n".join([*mod, s])))

        def emit(path, deps, private_dep, body, expose=False):
            origin = (f"/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/{stem}.lean\n"
                      f"   Revision {PIN}. See NOTICES/KrishnaswamiSSA. -/")
            imp = "\n".join(["public import " + d for d in deps] +
                            (["import " + private_dep] if private_dep else []))
            pre = ("@[expose] " if expose else "") + "public section"
            opens = ("open _root_.SSA.Pool\n"
                     "open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty "
                     "stripTok_smul LibSt LbThr)\nopen Nom SepAlg\nopen scoped Pointwise ProdAlg")
            if stem.startswith("PoolLazyBackInv"):
                opens += ("\nopen _root_.SSA.SC.Pool (tk tk_join tk_hdl tk_cell tk_runTok tk_emp tk_eq_of_snd"
                          " tk_subset_left tk_subset_right tk_subset_supp tk_subset_supp_part)")
            content = ["module", imp, origin, pre, "universe u", "namespace " + VER, opens, *body, "end " + VER]
            sources[path] = "\n\n".join(p for p in content if p) + "\n"

        deps = imports(stem, text)
        parents = {n for n, _ in retained}
        retained.extend((n, owner) for n, (_, owner, kind) in old.items()
                        if kind == "ctor" and n.rpartition(".")[0] in parents)
        if defs or retained:
            emit(pub + ".Defs", deps, None, [exports(retained), render(defs)], True)
            deps = [pub + ".Defs"]
        if bodies:
            emit(impl, deps, None, [render(bodies)])
        emit(pub + ".Thms", deps, impl if bodies else None, [render(headers)])
    if unused:
        raise ValueError(f"Unknown parameter entries {unused.keys()}")
    return sources, mapping


def name_table(inputs, mapping):
    rows = dict(mapping)
    for stem, text in inputs.items():
        for n, kind, _, _, decl in cmds(text):
            if kind not in {"structure", "inductive"}:
                continue
            target = mapping[n][1]
            aux = [("rec", "rec")]
            if kind == "structure":
                aux.append(("mk", "ctor"))
                fields = re.findall(r"^  ([\w']+) :", decl, re.M)
                aux += [(field, "projection") for field in fields]
            else:
                ctors = re.findall(r"^  \| ([\w']+)", decl, re.M)
                aux += [(ctor, "ctor") for ctor in ctors]
            for suffix, typ in aux:
                rows[f"{n}.{suffix}"] = (stem, f"{target}.{suffix}", typ)
    for n, (stem, target, kind) in historical().items():
        if kind == "derived":
            rows[n] = (stem, target, kind)
    ordered = sorted((s, n, p, k) for n, (s, p, k) in rows.items())
    return "module\tsource_name\tpublic_name\tkind\n" + "".join("\t".join(r) + "\n" for r in ordered)
