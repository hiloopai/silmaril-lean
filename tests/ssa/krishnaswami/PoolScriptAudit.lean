module

import Lean

/-! Compare Neel Krishnaswami's SC additions at 289d585a and e305ed93 in two Lean environments.
The reference keeps the proofs at their original names. The public port has
separate proof modules. Adapted from `PoolSidesAudit.lean`. See `check_pool_script.py` for the reference imports. -/

open Lean

private def constants (env : Environment) (prefixes : List Name) : Array ConstantInfo := Id.run do
  let mut cs := #[]
  for m in env.header.modules, data in env.header.moduleData do
    if prefixes.any (·.isPrefixOf m.module) then cs := cs ++ data.constants
  return cs

private def sourceName (n : Name) : Name := Id.run do
  let k := (privateToUserName? n).getD n
  for root in [`SSA.SC.Pool, `SSA.V289d585a.SC.Pool] do
    if (root ++ `Proofs).isPrefixOf k then return k.replacePrefix (root ++ `Proofs) root
  return k

-- Keep the written binder names and binder information. Elaboration in
-- different modules gives auto-generated binders different macro scopes.
private def signature (e : Expr) : Expr :=
  match e with
  | .forallE n t b i => .forallE n.eraseMacroScopes (signature t) (signature b) i
  | .lam n t b i => .lam n.eraseMacroScopes (signature t) (signature b) i
  | .app f a => .app (signature f) (signature a)
  | .mdata _ b => signature b
  | _ => e

-- Explicit calls and field notation can infer different presentations of
-- the same implicit argument. Reduce just the pair and table projections.
private partial def body (e : Expr) : Expr :=
  e.replace fun a =>
    if a.isAppOfArity `Prod.fst 3 || a.isAppOfArity `Prod.snd 3 then Id.run do
      let pair := body a.appArg!
      if pair.isAppOfArity `Prod.mk 4 then
        return some (if a.isAppOf `Prod.fst then pair.appFn!.appArg! else pair.appArg!)
      return some (.app (body a.appFn!) pair)
    else if a.isAppOfArity `SSA.Pool.Cfg.toTbl 6 then Id.run do
      let cfg := body a.appArg!
      if cfg.isAppOfArity `SSA.Pool.Cfg.withTbl 7 then return some cfg.appArg!
      return some (.app (body a.appFn!) cfg)
    else none

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `Pinned}] {} (level := .private)
  let port ← importModules #[{module := `Silmaril.SSA.KrishnaswamiPoolScript.Thms}] {} (level := .private)
  let orig := constants src [`RefPoolNamesMade, `RefPoolSidesOne, `RefPoolUnifSwap,
    `RefPoolScript, `RefPoolUnifSecret, `RefReplay289, `Pinned]
  let copied := constants port
    [`Silmaril.SSA.KrishnaswamiPoolScript, `Silmaril.Proofs.SSA.KrishnaswamiPoolScript]
  let mut index : Std.HashMap Name ConstantInfo := {}
  for c in orig do
    let n := sourceName c.name
    if index.contains n then throw <| IO.userError s!"Duplicate source name {n}"
    index := index.insert n c
  let mut names : Std.HashMap Name Name := {}
  let mut forward : Std.HashMap Name Name := {}
  for c in copied do
    let n := sourceName c.name
    let some a := index[n]? | throw <| IO.userError s!"Extra declaration {c.name}"
    if isPrivateName a.name != isPrivateName c.name then throw <| IO.userError s!"Visibility at {n}"
    names := names.insert c.name a.name
    if a.name == n && c.name != n && (port.find? n).isSome then
      forward := forward.insert n c.name
  -- All references outside the release retain their exact names.
  let rename (e : Expr) := e.replace fun a => match a with
    | .const n us => (names[n]?).map (mkConst · us)
    | _ => none
  let mut seen : NameHashSet := {}
  for c in copied do
    let a := index[sourceName c.name]!
    unless a.isTheorem == c.isTheorem && a.isDefinition == c.isDefinition do
      throw <| IO.userError s!"Declaration kind mismatch at {c.name}"
    unless a.levelParams == c.levelParams && (signature a.type).equal (signature (rename c.type)) do
      throw <| IO.userError s!"Type or binder mismatch at {c.name}"
    if let some impl := forward[c.name]? then
      let target := mkConst impl (c.levelParams.map mkLevelParam)
      unless c.isTheorem && (c.value? true).map Expr.eta == some target do
        throw <| IO.userError s!"Header at {c.name} does not forward to {impl}"
    else
      -- Lean emits this equation in two modules. Compare both bodies.
      if seen.contains a.name && a.name != `SSA.SC.Pool.SHist.snoc.eq_1 then
        throw <| IO.userError s!"Duplicate implementation at {a.name}"
      seen := seen.insert a.name
      unless (a.value? true).map body == (c.value? true).map (body ∘ rename) do
        throw <| IO.userError s!"Body mismatch at {c.name}"
  unless seen.size == orig.size && orig.size == 166 && copied.size == 223 && forward.size == 56 do
    throw <| IO.userError "Incomplete port"
  IO.println s!"Compared {seen.size} source constants and {forward.size} header proofs."
