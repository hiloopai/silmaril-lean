module

import Lean
import Lean.Util.FoldConsts

/-! Check declaration ownership and transitive axioms for the five Thread modules at 4b3f8f5b. -/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiDetRuns.Thread
private def proofs := `Silmaril.Proofs.SSA.KrishnaswamiDetRuns.Thread
private def pool := `SSA.V4b3f8f5b.SC.Pool

private def owner (env : Environment) (n expected : Name) : IO Unit := do
  let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"Missing {n}"
  let actual := env.header.moduleNames[idx.toNat]!
  unless actual == expected do throw <| IO.userError s!"{n} belongs to {actual}, expected {expected}"

private def checkNames (env : Environment) : IO Unit := do
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/det-runs-thread-names.tsv"
  let mut seen : NameHashSet := {}
  for row in rows[1:] do
    let [source, target, mod] := row.splitOn "\t" | throw <| IO.userError "Malformed inventory"
    let n := target.toName
    unless (`SSA.SC.Pool).isPrefixOf source.toName &&
        n == source.toName.replacePrefix `SSA.SC.Pool pool &&
        (`SSA.SC.Thread).isPrefixOf mod.toName && !seen.contains n do
      throw <| IO.userError s!"Invalid source mapping for {source}"
    seen := seen.insert n
    let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
    let stem := mod.toName.replacePrefix `SSA.SC.Thread api
    owner env n (stem ++ (if c.isTheorem then `Thms else `Defs))
  unless seen.size == 26 do throw <| IO.userError "Expected 26 versioned author names"
  for n in [`DetR, `UnitR, `RoR, `NbR] do
    owner env (`SSA.Pool ++ n) `Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffR.Defs
  owner env `SSA.RunEffects.DetClosure.DetR `Silmaril.SSA.RunEffects.DetClosure.Defs
  for n in [`DetR.closed, `DetR.of_single, `DetR.iff_closure, `DetR.iff_single,
      `DetR.standard_iff, `UnitR.standard_iff] do
    owner env (pool ++ n) (api ++ `Compatibility.Thms)

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := api ++ `Thms}] {} (level := .private)
  checkNames env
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
