module

import Lean
import Lean.Util.FoldConsts

/-! Audit the full declaration graph, including private bodies, from both row 6 directories. -/

open Lean

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let api := `Silmaril.SSA.RunCong.Holed
  let proofs := `Silmaril.Proofs.SSA.RunCong.Holed
  let env ← importModules #[{module := api ++ `Thms}] {} (level := .private)
  for root in [api, proofs] do
    forEachModuleInDir (root.toString.replace "." "/") fun suffix => do
      unless (env.getModuleIdx? (root ++ suffix)).isSome do
        throw <| IO.userError s!"Module missing from audit: {root ++ suffix}"
  let mut todo : Array Name := #[]
  for m in env.header.modules, data in env.header.moduleData do
    unless api.isPrefixOf m.module || proofs.isPrefixOf m.module do continue
    unless m.importAll && m.hasData && data.isModule do
      throw <| IO.userError s!"Missing private data for {m.module}"
    for dep in data.imports do
      if (`Silmaril.Proofs).isPrefixOf dep.module &&
          (!proofs.isPrefixOf dep.module || (dep.isExported && api.isPrefixOf m.module)) then
        throw <| IO.userError s!"Unexpected proof import {dep.module} in {m.module}"
    todo := todo ++ data.constants.map (·.name)
  let count := todo.size
  for n in [`SSA.Pool.Fill.HasRuns, `SSA.Pool.HoledRuns, `SSA.Pool.HoledRuns.validRuns,
      `SSA.Pool.HoledRuns.leR_runs, `SSA.Pool.HoledRuns.equivR_runs, `SSA.RunEffects.RegLe.holed_runs,
      `SSA.Designated.SC.PoolRelRuns.Reg.holed_runs] do
    unless todo.contains n do throw <| IO.userError s!"Unexpected owner of {n}"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let banned := [`SSA.Machine.SafeD, `SSA.Machine.SafeDRev, `SSA.Pool.SafeRet, `SSA.Pool.SafeRetRev,
    `SSA.Pool.Holed, `SSA.Pool.HoledRev, `SSA.Designated.SC.CValidReg]
  -- Check axioms through every body. Separately reject structural safety
  -- outside the author's two unconditional base rules for bottom and return.
  for checkPremises in [false, true] do
    let mut pending := todo
    let mut seen : NameHashSet := {}
    while let some n := pending.back? do
      pending := pending.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some c := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
      if (c.isAxiom && !allowed.contains n) || (checkPremises && banned.contains n) then
        throw <| IO.userError s!"Unexpected dependency {n}"
      if checkPremises && [`SSA.Pool.ValidRuns.proof_bot, `SSA.Pool.ValidRuns.proof_ret].contains n then
        pending := pending ++ c.type.getUsedConstants
      else
        for dep in c.getUsedConstantsAsSet do
          unless seen.contains dep do pending := pending.push dep
    unless checkPremises do IO.println s!"Transitive axioms: {allowed.filter seen.contains}"
  IO.println s!"Audited {count} local constants."
