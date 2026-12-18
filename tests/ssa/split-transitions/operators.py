"""Check native applications in both compilers before comparing their paired spellings."""

from inventory import HERE, core, prior, require

# The previously released cumulative table contains unconditional substitutions.
# Remove all six from BOTH of this topic's temporary maps. No other new
# substitution for a non-SSA constant is allowed.
SET_ALIASES = {"Union.union": "Max.max", "Inter.inter": "Min.min",
               "Finset.instUnion": "Finset.instMax", "Finset.instInter": "Finset.instMin",
               "Set.instUnion": "Set.instMax", "Set.instInter": "Set.instMin"}
EXTERNAL = {"instOmegaCompletePartialOrderForall": "Pi.instOmegaCompletePartialOrder",
            "«commandDerive_rule_set_As_,_At_With_»": "SSA.Va743ddf4.Ref.ruleSetSyntax"}


def write_map(path, layers):
    clean = []
    for layer in layers:
        restricted = {}
        for k, v in layer.items():
            if k in SET_ALIASES:
                require(v == SET_ALIASES[k], "Unexpected operator mapping for " + k)
                continue
            require((k.startswith("SSA.") and v.startswith("SSA.")) or EXTERNAL.get(k) == v,
                    "Unexpected external mapping " + k)
            restricted[k] = v
        clean.append(restricted)
    prior.write_map(path, clean)


def constructors(tmp, directory, imports):
    text = (HERE / "Constructors.lean").read_text()
    text = text.replace("import Mathlib.Data.Finset.Lattice.Basic", "\n".join("import " + i for i in imports))
    if imports == ["SSA"]:
        text = text.removeprefix("module\n")
        # Specialize only the left sides of the four rfl tests.
        for carrier in ("Finset", "Set"):
            for op, side in (("Max", "Union"), ("Min", "Inter")):
                start = f"@{op}.{op.lower()} ({carrier} α) (@{carrier}.inst{op}"
                end = f"@{side}.{side.lower()} ({carrier} α) (@{carrier}.inst{side}"
                require(text.count(start) == 1, "Missing explicit constructor test")
                text = text.replace(start, end)
    names = ("finiteUnion", "finiteInter", "setUnion", "setInter")
    text += "".join("#print axioms SplitTransitions." + n + "\n" for n in names)
    (tmp / "Constructors.lean").write_text(text)
    checks = core.lean(tmp, tmp / "Constructors.lean", cwd=directory).decode().splitlines()
    for n, line in zip(names, checks, strict=True):
        require("SplitTransitions." + n + "'" in line, "Missing constructor proof " + n)
        if not line.endswith("does not depend on any axioms"):
            _, sep, deps = line.partition("depends on axioms: [")
            allowed = {"propext", "Classical.choice", "Quot.sound"}
            require(sep and deps.endswith("]") and set(deps[:-1].split(", ")) <= allowed,
                    "Unexpected axioms for " + n)


def include(code):
    # Both generated drivers already import Lean. Keep the matcher identical
    # in the standalone snapshot and cumulative DAG checker.
    text = (HERE / "Pair.lean").read_text()
    key = "open Lean\n"
    require(code.count(key) == 1, "Unexpected driver imports")
    return code.replace(key, text[text.index("namespace SplitPair\n"):] + "\n" + key)


def snapshot(code):
    code = include(code)
    rename = "  let f := if orig then rename table else id"
    require(code.count(rename) == 1, "Missing snapshot name map")
    code = code.replace(rename, "  let f (n : Name) := if orig && n.getRoot == `SSA then rename table n else n")
    mark = "  if orig then checkImpact env table inventory"
    require(code.count(mark) == 1, "Missing impact check")
    code = code.replace(mark, mark + "\n  SplitPair.controls env orig")
    # Render the same record twice. The native stream retains both native
    # constants. Both streams use the ordinary SSA edition map.
    start = code.index("    let data ← match kind, c with")
    record = code[start:].replace("encode f ", "enc ").replace("IO.println <| ", "return ")
    return (code[:start] + "    let render (enc : Expr → IO Json) : IO String := do\n"
            + "".join("  " + s + "\n" for s in record.splitlines()) + """
    let count ← IO.mkRef 0
    IO.println (← render (encode f))
    IO.println (← render fun e => do
      let (alt, hits) ← IO.ofExcept (SplitPair.checked env orig false e)
      count.modify (· + hits)
      encode f alt)
    IO.println (← count.get)
""")


def cumulative(code):
    # Validate native closed expressions in the exporting kernel and keep
    # the DAG raw. Translate complete roots only on the verifying side.
    key = "  let sig ← encode (expand env c.type)"
    tail = "  emit (.decl"
    start, end = code.index(key), code.index(tail)
    checked = code[start:end].replace("encode (expand env ", "native (expand env ")
    code = code[:start] + """  let native (e : Expr) : Write Nat := do
    let _ ← IO.ofExcept (SplitPair.checked env true true e)
    encode e
""" + checked + code[end:]
    key = "  let typ := inst nodes[d.sig]!"
    require(code.count(key) == 1, "Missing public declaration check")
    code = code.replace(key, """  let checkPublic (e : Expr) : IO Unit := do
    let _ ← IO.ofExcept (SplitPair.checked env false true e)
  checkPublic c.type
  if let .defnInfo v := c then checkPublic v.value
  if let .recInfo v := c then
    for rule in v.rules do checkPublic rule.rhs
""" + key)
    key = "      let (n, ok) ← checkDecl env visible get nodes file d"
    require(code.count(key) == 1, "Missing cumulative comparison")
    return include(code.replace(key, """      let convert := fun i : Nat => SplitPair.fromHistory nodes[i]!
      let sig ← convert d.sig
      let val ← d.value.mapM convert
      let rules ← d.reductions.mapM convert
      let first := #[sig] ++ val.toList.toArray
      let item := { d with
        sig := 0
        value := val.map (fun _ => 1)
        reductions := (List.range rules.length).map (first.size + ·) }
      let (n, ok) ← checkDecl env visible get (first ++ rules.toArray) file item"""))
