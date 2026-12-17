module

import Lean
import Lean.Util.FoldConsts

/-! Check the API and implementation of Neel Krishnaswami's (F0) against
the [name table](../../../docs/ssa/ssa-v2/unif-left-names.tsv).
The optional source check uses a separate environment for the unsplit file. -/

open Lean

private def root := `Silmaril.SSA.KrishnaswamiUnifLeft
private def topic := root ++ `Thread.PoolUnifLeft
private def proofMod := `Silmaril.Proofs.SSA.KrishnaswamiUnifLeft.Thread.PoolUnifLeft

private def get (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
  return c

-- Compare binder names and implicitness as well as the types of all arguments.
private def signature : Expr → Expr
  | .forallE n t b i => .forallE n.eraseMacroScopes (signature t) (signature b) i
  | .lam n t b i => .lam n.eraseMacroScopes (signature t) (signature b) i
  | .app f x => .app (signature f) (signature x)
  | .proj n i e => .proj n i (signature e)
  | .mdata _ e => signature e
  | e => e

private def inventory (env visible : Environment) : IO (NameMap Name) := do
  let mut names : NameMap Name := {}
  for line in (← IO.FS.lines "docs/ssa/ssa-v2/unif-left-names.tsv")[1:] do
    let [key, header, proof] := line.splitOn "\t" | throw <| IO.userError "Invalid table row"
    let n := key.toName
    let c ← get env n
    unless visible.contains n && !names.contains n do throw <| IO.userError s!"Invalid entry {n}"
    let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"Missing owner of {n}"
    let mod := env.header.moduleNames[idx.toNat]!
    unless mod == header.toName do throw <| IO.userError s!"Wrong owner at {n}"
    names := names.insert n n
    if proof == "-" then
      unless n == `SSA.SC.Pool.Env.leftOnly && c.isDefinition && mod == topic ++ `Defs do
        throw <| IO.userError s!"Unexpected definition {n}"
    else
      let p := proof.toName
      let b ← get env p
      let some idx := env.getModuleIdxFor? p | throw <| IO.userError s!"Missing owner of {p}"
      unless mod == topic ++ `Thms && env.header.moduleNames[idx.toNat]! == proofMod &&
          !visible.contains p && !names.contains p && c.isTheorem && b.isTheorem &&
          c.type == b.type && c.levelParams == b.levelParams &&
          (c.value? true).map Expr.eta == some (mkConst p (c.levelParams.map mkLevelParam)) do
        throw <| IO.userError s!"Incorrect forwarding of {n} to {p}"
      names := names.insert p n
  let mut found : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    let isTopic := root.isPrefixOf m.module || m.module == proofMod
    if isTopic && !(m.importAll && m.hasData && data.isModule) then
      throw <| IO.userError "Missing private data"
    for c in data.constants do
      if isTopic != names.contains c.name || found.contains c.name then
        throw <| IO.userError s!"Unexpected declaration or owner at {c.name}"
      if isTopic then found := found.insert c.name
  unless names.size == 23 && found.size == names.size do throw <| IO.userError "Incomplete table"
  IO.println "12 public declarations and 11 private-import proof references."
  return names

private def closure (env : Environment) (names : NameMap Name) : IO Unit := do
  let mut todo := names.toList.map Prod.fst
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut used : NameHashSet := {}
  while let n :: tail := todo do
    todo := tail
    if used.contains n then continue
    used := used.insert n
    let c ← get env n
    if c.isAxiom && !allowed.contains n then throw <| IO.userError s!"Unexpected axiom {n}"
    for d in c.getUsedConstantsAsSet do
      unless used.contains d do todo := d :: todo
  IO.println s!"{used.size} reachable constants. Transitive axioms {allowed.filter used.contains}."

private def compare (env : Environment) (names : NameMap Name) : IO Unit := do
  let src ← importModules #[{module := `Original}] {} (level := .private)
  let mut source : NameHashSet := {}
  for m in src.header.modules, data in src.header.moduleData do
    unless m.module == `Original do continue
    for c in data.constants do
      unless names.contains c.name && !source.contains c.name do
        throw <| IO.userError s!"Unexpected reference declaration {c.name}"
      source := source.insert c.name
  unless source.size == 12 do throw <| IO.userError "Incomplete source"
  let translate (e : Expr) := e.replace fun t => match t with
    | .const n us => (names.find? n).map (mkConst · us)
    | _ => none
  for (n, k) in names.toList do
    unless source.contains k do throw <| IO.userError s!"Unknown source for {n}"
    let c ← get env n
    let s ← get src k
    if n == k then
      unless c.levelParams == s.levelParams && (signature c.type).equal (signature s.type) do
        throw <| IO.userError s!"Signature mismatch at {n}"
      if c.isTheorem then continue
    let equal := match c, s with
      | .defnInfo x, .defnInfo y => x.safety == y.safety && translate x.value == y.value
      | .thmInfo x, .thmInfo y => translate x.value == y.value
      | _, _ => false
    unless equal do throw <| IO.userError s!"Kind or body mismatch at {k}"
  IO.println "12 exact signatures, one definition and 11 proof values. No new inductives or recursors."

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let imports := #[{module := root ++ `Thms : Import}]
  let visible ← importModules imports {} (level := .exported)
  let env ← importModules imports {} (level := .private)
  let names ← inventory env visible
  closure env names
  match args with
  | [] => pure ()
  | ["--compare"] => compare env names
  | _ => throw <| IO.userError "Expected no arguments or --compare"
