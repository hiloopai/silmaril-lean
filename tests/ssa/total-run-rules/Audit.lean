module

import Lean
import Lean.Util.FoldConsts

/-! Public ownership and transitive axioms of the extension to Krishnaswami's run rules. -/

open Lean

private def root := `Silmaril.SSA.TotalRunRules
private def proofs := `Silmaril.Proofs.SSA.TotalRunRules

private def expected : List (Name × List Name) := [
  (`Fork.Thms, [`start_of_join, `localReg_iff, `forkFirst, `forkPast]),
  (`Local.Thms, [`local_total_at, `local_total, `local_noDivAt_iff]),
  (`Models.Thms, [`EquationLaws.pool, `DerOn.erased, `EquationLaws.standard, `standardStep,
    `DerOn.standard]),
  (`Partial.Defs, [`PartialInv, `DerOn]),
  (`Partial.Thms, [`DerOn.step, `DerOn.induction_step, `DerOn.erase, `derOn_iff, `DerOn.roInv,
    `not_total_inv]),
  (`Progress.Defs, [`NoDivAt, `Quiet]),
  (`Progress.Thms, [`NoDivAt.of_total, `NoDivAt.of_le, `NoDivAt.quiet, `Quiet.ends, `det, `discard]),
  (`Regions.Defs, [`RegQuiet]),
  (`Regions.Thms, [`noDivAt_iff, `regQuiet, `of_le, `of_total, `detReg, `discardReg]),
  (`Sound.Defs, [`EquationLaws]),
  (`Sound.Thms, [`stepInOrder, `DerOn.soundInOrder, `stepOrder, `DerOn.soundOrder])
]

private def owner (env : Environment) (n expected : Name) : IO Unit := do
  let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"Unavailable {n}"
  let actual := env.header.moduleNames[idx.toNat]!
  unless actual == expected do throw <| IO.userError s!"{n} belongs to {actual}, expected {expected}"

private def checkNames (env : Environment) : IO (Array Name) := do
  let mut names := #[]
  for (stem, ns) in expected do
    for short in ns do
      let name := `SSA.TotalRunRules ++ short
      unless (env.find? name).isSome do throw <| IO.userError s!"Unavailable {name}"
      owner env name (root ++ stem)
      names := names.push name
  return names

private def audit (env : Environment) (names : Array Name) : IO Unit := do
  let mut todo := names
  let mut modules := 0
  for m in env.header.modules, data in env.header.moduleData do
    unless root.isPrefixOf m.module || proofs.isPrefixOf m.module do continue
    unless m.importAll && m.hasData && data.isModule do
      throw <| IO.userError s!"Missing private data for {m.module}"
    modules := modules + 1
    for dep in data.imports do
      if (`Silmaril.Proofs).isPrefixOf dep.module &&
          (!proofs.isPrefixOf dep.module || (dep.isExported && root.isPrefixOf m.module)) then
        throw <| IO.userError s!"Unexpected proof import {dep.module}"
    todo := todo ++ data.constants.map (·.name)
  unless modules == 17 do throw <| IO.userError s!"Unexpected module count {modules}"
  let count := todo.size - names.size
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
  IO.println s!"Checked {names.size} public owners and {count} local constants."
  IO.println s!"Transitive axioms are {allowed.filter seen.contains}."

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let imports : Array Import := #[{ module := root ++ `Thms }]
  let names ← checkNames (← importModules imports {} (level := .exported))
  audit (← importModules imports {} (level := .private)) names
