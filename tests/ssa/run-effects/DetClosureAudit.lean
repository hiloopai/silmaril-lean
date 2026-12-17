module

import Lean
import Lean.Util.FoldConsts

/-! Audit the closure, the original witness predicate and both standard proof dependencies. -/

open Lean

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let api := `Silmaril.SSA.RunEffects.DetClosure
  let proofs := `Silmaril.Proofs.SSA.RunEffects.DetClosure
  let env ← importModules #[{module := api ++ `Thms}] {} (level := .private)
  for root in [api, proofs] do
    forEachModuleInDir (root.toString.replace "." "/") fun suffix => do
      unless (env.getModuleIdx? (root ++ suffix)).isSome do
        throw <| IO.userError s!"Missing module {root ++ suffix}"
  let mut todo : Array Name := #[]
  for m in env.header.modules, data in env.header.moduleData do
    unless api.isPrefixOf m.module || proofs.isPrefixOf m.module do continue
    unless m.importAll && m.hasData && data.isModule do
      throw <| IO.userError s!"Missing private data for {m.module}"
    for dep in data.imports do
      if (`Silmaril.Proofs).isPrefixOf dep.module &&
          (!proofs.isPrefixOf dep.module || (dep.isExported && api.isPrefixOf m.module)) then
        throw <| IO.userError s!"Unexpected proof import {dep.module}"
    todo := todo ++ data.constants.map (·.name)
  let count := todo.size
  for (n, mod) in [
      (`SSA.Pool.DetR, `Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffR.Defs),
      (`SSA.RunEffects.DetClosure.DetR, api ++ `Defs),
      (`SSA.RunEffects.DetClosure.least, api ++ `Basic.Thms),
      (`SSA.RunEffects.DetClosure.standard_iff, api ++ `Thms)] do
    let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"Missing {n}"
    unless env.header.moduleNames[idx.toNat]! == mod do throw <| IO.userError s!"Wrong owner for {n}"
  let some bridge := env.find? `SSA.RunEffects.DetClosure.standard_iff
    | throw <| IO.userError "Missing standard bridge"
  for n in [`SSA.RunEffects.DetSeq.standard, `SSA.RunEffects.DetLoop.standard] do
    unless bridge.getUsedConstantsAsSet.contains n do throw <| IO.userError s!"Missing dependency {n}"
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
  IO.println s!"Audited {count} local constants. Transitive axioms are {allowed.filter seen.contains}."
