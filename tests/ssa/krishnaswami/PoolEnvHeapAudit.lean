module

import Lean

/-! Check the unique public owners of Neel Krishnaswami's SC pool heap theorems.
With `--compare`, use the independently elaborated module from `check_pool_env_heap.py`. -/

open Lean

private def root := `Silmaril.SSA.KrishnaswamiPoolEnvHeap
private def proofs := `Silmaril.Proofs.SSA.KrishnaswamiPoolEnvHeap
private def ns := `SSA.SC.Pool
private def theorems := [`prod_tok_env, `FitsAt.env_heap, `FitsAt.valSwap, `Fits.valSwap,
  `Step.env_heap, `Step.valSwap]

private def owners (env : Environment) : IO Unit := do
  let mut expected : Std.HashMap Name Name := {}
  for n in theorems do
    expected := expected.insert (ns ++ n) (root ++ `Thread.PoolEnvHeap.Thms)
    if (env.find? (`SSA.Pool ++ n)).isSome || (env.find? (ns ++ `Proofs ++ n)).isSome then
      throw <| IO.userError s!"Duplicate declaration or exposed implementation at {n}"
  for n in [`FitsAt, `Fits, `Step] do
    expected := expected.insert (`SSA.Pool ++ n) `Silmaril.SSA.Krishnaswami.Thread.PoolParts.Defs
  for (n, m) in [
    (`SSA.Pool.ValSwap, `Silmaril.SSA.KrishnaswamiTokNamed.Thread.PoolTokNamed.Defs),
    (`SSA.BigJoin, `Silmaril.SSA.Krishnaswami.Thread.BigJoin.Defs),
    (`SSA.Machine.LocalAct, `Silmaril.SSA.Krishnaswami.Par.Acts.Defs),
    (`SSA.NomSepAlg.W1, `Silmaril.SSA.Krishnaswami.Run.Defs.Defs)] do
    expected := expected.insert n m
  let mut seen : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if let some owner := expected[c.name]? then
        unless m.module == owner && !seen.contains c.name && (env.find? c.name).isSome do
          throw <| IO.userError s!"Unexpected owner or visibility at {c.name}"
        seen := seen.insert c.name
  unless seen.size == expected.size do throw <| IO.userError "Missing public declaration"
  IO.println s!"Checked {seen.size} unique public owners."

private def constants (env : Environment) (roots : List Name) : IO (Array ConstantInfo) := do
  let mut cs := #[]
  for m in env.header.modules, data in env.header.moduleData do
    if roots.any (·.isPrefixOf m.module) then
      unless m.importAll && m.hasData do throw <| IO.userError s!"Missing bodies in {m.module}"
      cs := cs ++ data.constants
  return cs

-- The reference uses SSA.Pool for field notation on the original types.
private def key (n : Name) : Name :=
  (((privateToUserName n).replacePrefix (ns ++ `Proofs) ns).replacePrefix ns `SSA.Pool)

-- Retain binder names and implicitness, ignoring elaborator scopes and annotations.
private def signature : Expr → Expr
  | .forallE n t b i => .forallE n.eraseMacroScopes (signature t) (signature b) i
  | .lam n t b i => .lam n.eraseMacroScopes (signature t) (signature b) i
  | .letE n t v b d => .letE n.eraseMacroScopes (signature t) (signature v) (signature b) d
  | .proj n i e => .proj n i (signature e)
  | .app f a => .app (signature f) (signature a)
  | .mdata _ b => signature b
  | e => e

private def compareSource (port src : Environment) : IO Unit := do
  if (src.getModuleIdx? (root ++ `Thread.PoolEnvHeap.Thms)).isSome ||
      (src.getModuleIdx? (proofs ++ `Thread.PoolEnvHeap)).isSome then
    throw <| IO.userError "Reference imports the port"
  let orig ← constants src [`PinnedPoolEnvHeap]
  let copied ← constants port [root, proofs]
  let mut index : Std.HashMap Name ConstantInfo := {}
  for c in orig do
    if index.contains (key c.name) then throw <| IO.userError s!"Duplicate reference {c.name}"
    index := index.insert (key c.name) c
  let mut names : Std.HashMap Name Name := {}
  let mut wrappers : Std.HashMap Name Name := {}
  for n in theorems do wrappers := wrappers.insert (ns ++ n) (ns ++ `Proofs ++ n)
  for c in copied do
    let some a := index[key c.name]? | throw <| IO.userError s!"Extra constant {c.name}"
    if isPrivateName a.name != isPrivateName c.name then throw <| IO.userError s!"Visibility at {c.name}"
    names := names.insert c.name a.name
  let rename (e : Expr) := e.replace fun a => match a with
    | .const n us => (names[n]?).map (mkConst · us)
    | _ => none
  let mut seen : NameHashSet := {}
  for c in copied do
    let a := index[key c.name]!
    unless a.isTheorem == c.isTheorem && a.isDefinition == c.isDefinition &&
        a.levelParams == c.levelParams && (signature a.type).equal (signature (rename c.type)) do
      throw <| IO.userError s!"Kind, universe or signature mismatch at {c.name}"
    if let some impl := wrappers[c.name]? then
      let target := mkConst impl (c.levelParams.map mkLevelParam)
      unless c.isTheorem && (c.value? true).map Expr.eta == some target do
        throw <| IO.userError s!"Header at {c.name} does not forward to {impl}"
    else
      if seen.contains a.name then throw <| IO.userError s!"Duplicate implementation at {a.name}"
      seen := seen.insert a.name
      let some body := a.value? true | throw <| IO.userError s!"Missing reference body {a.name}"
      unless some body == (c.value? true).map rename do
        throw <| IO.userError s!"Body mismatch at {c.name}"
  unless seen.size == orig.size && copied.size == orig.size + wrappers.size do
    throw <| IO.userError "Incomplete port"
  IO.println s!"Compared {seen.size} source constants and {wrappers.size} forwarding theorems."

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let imports : Array Import := #[{module := root ++ `Thms}]
  owners (← importModules imports {} (level := .exported))
  match args with
  | [] => pure ()
  | ["--compare"] =>
    let port ← importModules imports {} (level := .private)
    let src ← importModules #[{module := `PinnedPoolEnvHeap}] {} (level := .private)
    compareSource port src
  | _ => throw <| IO.userError "Expected no argument or --compare"
