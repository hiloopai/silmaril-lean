module

import Lean
import Lean.Util.FoldConsts

/-! Check the public name table for Krishnaswami's 014e1d3a update and
audit proof dependencies, including those of the reused declarations. -/

open Lean

private def root := `Silmaril.SSA.KrishnaswamiSharedRuns
private def proofs := `Silmaril.Proofs.SSA.KrishnaswamiSharedRuns
private def examples := `Silmaril.SSA.KrishnaswamiRunOrder.Std
private def inventory := "docs/ssa/ssa-v2/shared-runs-names.tsv"

private def owner (env : Environment) (n expected : Name) : IO Unit := do
  let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"Unavailable {n}"
  let actual := env.header.moduleNames[idx.toNat]!
  unless actual == expected do throw <| IO.userError s!"{n} belongs to {actual}, expected {expected}"

private def checkNames (env : Environment) : IO (Array Name) := do
  let mut sources : NameHashSet := {}
  let mut names := #[]
  for row in (← IO.FS.lines inventory)[1:] do
    let [src, dst, _, mod, change] := row.splitOn "\t" | throw <| IO.userError "Invalid name table"
    unless !(sources.contains src.toName) && !(names.contains dst.toName) do
      throw <| IO.userError s!"Duplicate name at {src}"
    sources := sources.insert src.toName
    let some c := env.find? dst.toName | throw <| IO.userError s!"Unavailable {dst}"
    owner env c.name mod.toName
    unless root.isPrefixOf mod.toName == (change == "versioned" || change == "new") do
      throw <| IO.userError s!"Wrong release for {dst}"
    if change == "versioned" || src == "SSA.SC.Std.prog3_eq_noRo" then
      for k in [`SSA.Ref.CRuleD16.NoDetRo, `SSA.RunOrder.Ref.CDerOn] do
        unless c.type.getUsedConstants.contains k do
          throw <| IO.userError s!"Missing {k} in {dst}"
    names := names.push c.name
  unless names.size == 63 do throw <| IO.userError "Expected 63 names"
  owner env `SSA.V014e1d3a.SC.Pool.blocked_closed_iff_stuckAt_of_safeD
    (root ++ `Thread.PoolClosedStuck.Thms)
  return names

private def audit (env : Environment) (names : Array Name) : IO Unit := do
  let mut todo := names
  for m in env.header.modules, data in env.header.moduleData do
    unless root.isPrefixOf m.module || proofs.isPrefixOf m.module do continue
    unless m.importAll && m.hasData && data.isModule do
      throw <| IO.userError s!"Missing private data for {m.module}"
    for dep in data.imports do
      if (`Silmaril.Proofs).isPrefixOf dep.module &&
          (!proofs.isPrefixOf dep.module || (dep.isExported && root.isPrefixOf m.module)) then
        throw <| IO.userError s!"Unexpected proof import {dep.module}"
    todo := todo ++ data.constants.map (·.name)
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
  let old := #[`Example, `ExampleLock, `LeTEq, `UnitDeadlock, `UnitPred]
  let modules := #[root ++ `Thms] ++ old.map (examples ++ · ++ `Thms)
  let imports := modules.map fun n => {module := n : Import}
  let names ← checkNames (← importModules imports {} (level := .exported))
  audit (← importModules imports {} (level := .private)) names
