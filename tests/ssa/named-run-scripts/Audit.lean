module

import Lean
import Lean.Util.FoldConsts

/-! Public ownership and transitive axioms of Krishnaswami's (T1) script. -/

open Lean

private def root := `Silmaril.SSA.NamedRunScripts
private def proofs := `Silmaril.Proofs.SSA.NamedRunScripts

private def expected : List (Name × List Name) := [
  (`Defs, [`observer, `Exposure, `Realizes]),
  (`Names.Thms, [`frame_support, `cursor_names, `cursor_support_iff, `cursor_eq_iff, `named,
    `move_iff, `alternative]),
  (`Realization.Thms, [`named_at, `Exposure.visible, `realizes, `Realizes.visible, `realizable_iff]),
  (`Runs.Thms, [`reach_test_iff, `move_at_reach, `play_test_iff, `inf_test_iff, `order_at])
]

private def owner (env : Environment) (n expected : Name) : IO Unit := do
  let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"Unavailable {n}"
  let actual := env.header.moduleNames[idx.toNat]!
  unless actual == expected do throw <| IO.userError s!"{n} belongs to {actual}, expected {expected}"

private def checkNames (env : Environment) : IO (Array Name) := do
  let mut names := #[]
  for (stem, ns) in expected do
    for short in ns do
      let name := `SSA.NamedRunScripts ++ short
      unless (env.find? name).isSome do throw <| IO.userError s!"Unavailable {name}"
      owner env name (root ++ stem)
      names := names.push name
  for short in [`Script, `Visible, `Cursor, `Read, `Play] do
    owner env (`SSA.PoolScripts ++ short) `Silmaril.SSA.PoolScripts.Defs
  owner env `SSA.Pool.Env.Named `Silmaril.SSA.Krishnaswami.Thread.PoolEnv.Defs
  owner env `SSA.Pool.PoolLeR `Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Defs
  owner env `SSA.Sys.Inf `Silmaril.SSA.Krishnaswami.Run.Sys.Defs
  return names

private def audit (env : Environment) (names : Array Name) : IO Unit := do
  let mut todo := names
  let mut modules := 0
  let mut count := 0
  for m in env.header.modules, data in env.header.moduleData do
    unless root.isPrefixOf m.module || proofs.isPrefixOf m.module do continue
    unless m.importAll && m.hasData && data.isModule do
      throw <| IO.userError s!"Missing private data for {m.module}"
    modules := modules + 1
    for dep in data.imports do
      if (`Silmaril.Proofs).isPrefixOf dep.module &&
          (!proofs.isPrefixOf dep.module || (dep.isExported && root.isPrefixOf m.module)) then
        throw <| IO.userError s!"Unexpected proof import {dep.module}"
    for c in data.constants do
      count := count + 1
      if (`SSA.NamedRunScripts).isPrefixOf (privateToUserName c.name) then
        owner env c.name m.module
      -- Lean can regenerate an imported equation or congruence lemma. Visit
      -- the stored body even when name lookup selects the earlier copy.
      if c.isAxiom then throw <| IO.userError s!"Local axiom {c.name}"
      todo := todo.push c.name
      for dep in c.getUsedConstantsAsSet do todo := todo.push dep
  unless modules == 8 do throw <| IO.userError s!"Unexpected module count {modules}"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw <| IO.userError s!"Unknown constant {n}"
    if c.isAxiom && !allowed.contains n then throw <| IO.userError s!"Unexpected axiom {n}"
    for dep in c.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  IO.println s!"Checked {names.size} topic exports, 8 shared owners and {count} local constants."
  IO.println s!"Transitive axioms are {allowed.filter seen.contains}."

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let imports : Array Import := #[{ module := root ++ `Thms }]
  let names ← checkNames (← importModules imports {} (level := .exported))
  audit (← importModules imports {} (level := .private)) names
