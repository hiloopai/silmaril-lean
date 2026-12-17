module

import Lean

/-! Check the public name map for Neel Krishnaswami’s *ssa-v2* at `945d6214`.
Alongside the usual transitive axiom audit, check that each public declaration
points directly to the indicated earlier proof or predicate at its full type. -/

open Lean

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Silmaril.SSA.KrishnaswamiSwitch.Thms}] {} (level := .private)
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/switch-names.tsv"
  let mut sources : NameHashSet := {}
  let mut targets : NameHashSet := {}
  let mut modules : NameHashSet := {}
  let mut predicates := 0
  for row in rows.toList.drop 1 do
    let [mod, kind, before, after, earlier, target] := row.splitOn "\t"
      | throw <| IO.userError "Expected six columns"
    let src := before.toName
    let dst := target.toName
    unless src.getRoot == `SSA && after.startsWith "SSA." && before != after &&
        target == "SSA.V945d6214." ++ (after.drop 4).toString do
      throw <| IO.userError s!"Bad name mapping at {before}"
    if sources.contains src || targets.contains dst then
      throw <| IO.userError s!"Duplicate mapping at {before}"
    sources := sources.insert src
    targets := targets.insert dst
    modules := modules.insert mod.toName
    let some a := env.find? earlier.toName | throw <| IO.userError s!"Missing {earlier}"
    let some b := env.find? dst | throw <| IO.userError s!"Missing {target}"
    match kind with
    | "def" =>
      unless a.isDefinition && b.isDefinition do throw <| IO.userError s!"Expected predicate {dst}"
      predicates := predicates + 1
    | "theorem" =>
      unless a.isTheorem && b.isTheorem do throw <| IO.userError s!"Expected theorem {dst}"
    | _ => throw <| IO.userError s!"Unexpected kind {kind}"
    unless a.levelParams == b.levelParams && a.type.equal b.type do
      throw <| IO.userError s!"Type or binder changed at {dst}"
    unless b.value? true == some (mkConst a.name (a.levelParams.map mkLevelParam)) do
      throw <| IO.userError s!"{dst} is not a direct reference to {earlier}"
  unless targets.size == 108 && predicates == 13 && modules.size == 25 do
    throw <| IO.userError "Incomplete switch table"
  for data in env.header.moduleData do
    for c in data.constants do
      if (`SSA.V945d6214).isPrefixOf c.name && !targets.contains c.name then
        throw <| IO.userError s!"Unlisted {c.name}"
  IO.println s!"Checked {targets.size} public names including {predicates} predicates."
