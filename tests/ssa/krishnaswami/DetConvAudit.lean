module

import Lean
import Lean.Util.FoldConsts

/-! Check declaration ownership and transitive axioms for the deterministic converse at 990f4482. -/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiClosedRuns
private def proofs := `Silmaril.Proofs.SSA.KrishnaswamiClosedRuns
private def pool := `SSA.V4b3f8f5b.SC.Pool

private def owner (env : Environment) (n expected : Name) : IO Unit := do
  let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"Missing {n}"
  let actual := env.header.moduleNames[idx.toNat]!
  unless actual == expected do throw <| IO.userError s!"{n} belongs to {actual}, expected {expected}"

/-- Extra arguments, if supplied, are downstream stems under the same release root. -/
public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let stems := [`Thread.EffRConv, `Std.DetConv] ++ args.map String.toName
  let imports := stems.toArray.map (fun s => {module := api ++ s ++ `Thms : Import})
  let env ← importModules imports {} (level := .private)
  owner env (pool ++ `DetConv) (api ++ `Thread.EffRConv.Defs)
  owner env (pool ++ `DetConv.reverse_of_quiet) (api ++ `Thread.EffRConv.Thms)
  owner env (pool ++ `DetConv.of_single) (api ++ `Thread.EffRConv.Thms)
  owner env (pool ++ `DetConv.standard) (api ++ `Std.DetConv.Thms)
  owner env (pool ++ `DetR) `Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffR.Defs
  owner env `SSA.Pool.DetR `Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffR.Defs
  owner env `SSA.Pool.LeRet.ret_conv `Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRConv.Thms
  let mut todo : Array Name := #[]
  for m in env.header.modules, data in env.header.moduleData do
    unless stems.any (fun s => (api ++ s).isPrefixOf m.module ||
        (proofs ++ s).isPrefixOf m.module) do continue
    unless m.importAll && m.hasData && data.isModule do
      throw <| IO.userError s!"Missing private data for {m.module}"
    for dep in data.imports do
      if (`Silmaril.Proofs).isPrefixOf dep.module &&
          (!proofs.isPrefixOf dep.module || (dep.isExported && api.isPrefixOf m.module)) then
        throw <| IO.userError s!"Unexpected proof import {dep.module}"
    todo := todo ++ data.constants.map (·.name)
  let count := todo.size
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
    if c.isAxiom && !allowed.contains n then throw <| IO.userError s!"Unexpected axiom {n}"
    for dep in c.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  for n in [pool ++ `DetR.standard_iff, `SSA.Refinement.DeterministicPools.rigid_runs] do
    unless seen.contains n do throw <| IO.userError s!"Missing proof dependency {n}"
  IO.println s!"Audited {count} local constants. Transitive axioms are {allowed.filter seen.contains}."
