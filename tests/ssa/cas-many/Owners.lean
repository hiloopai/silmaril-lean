module

import Lean

/-! Check unique declaration ownership in the full private import
closure, including the original loop and both real pool relations. -/

open Lean

private def api := `Silmaril.SSA.CASMany
private def impl := `Silmaril.Proofs.SSA.CASMany

-- Lean generates these simplifier theorems on demand in independent
-- proof modules. Check every copy against the kernel environment.
private def generated (c : ConstantInfo) : Bool :=
  match c.name with
  | .str _ "eq_1" | .str _ "congr_simp" => c.isTheorem
  | _ => false

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := api ++ `Thms}] {} (level := .private)
  let source := #[
    (`SSA.RAV.Atomic.incr, `Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.Counter.Defs),
    (`SSA.RAV.RPoolStep, `Silmaril.SSA.KrishnaswamiDec16.RA.Sched.Defs),
    (`SSA.Machine.PoolStep, `Silmaril.SSA.Krishnaswami.Thread.Pool.Defs),
    (`Silmaril.SSA.MixedSCBounds.strong, `Silmaril.SSA.MixedSCBounds.Strong.Defs)]
  let mut expected : NameMap Name := {}
  let mut aux : NameHashSet := {}
  for (n, m) in source do expected := expected.insert n m
  for m in env.header.modules, data in env.header.moduleData do
    unless api.isPrefixOf m.module || impl.isPrefixOf m.module do continue
    unless m.importAll && m.hasData && data.isModule do
      throw <| IO.userError s!"Incomplete private data for {m.module}"
    for dep in data.imports do
      if (`Silmaril.Proofs).isPrefixOf dep.module &&
          (!impl.isPrefixOf dep.module || (dep.isExported && api.isPrefixOf m.module)) then
        throw <| IO.userError s!"Unexpected proof import {dep.module}"
    for c in data.constants do
      if impl.isPrefixOf m.module && generated c then
        aux := aux.insert c.name
        continue
      if expected.contains c.name then throw <| IO.userError s!"Duplicate local name {c.name}"
      expected := expected.insert c.name m.module
  let mut seen : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if aux.contains c.name then
        let some orig := env.find? c.name | throw <| IO.userError s!"Missing {c.name}"
        unless orig.isTheorem && c.isTheorem && c.type == orig.type &&
            c.value? true == orig.value? true do
          throw <| IO.userError s!"Inconsistent generated lemma {c.name} in {m.module}"
      let some target := expected.find? c.name | continue
      let some idx := env.getModuleIdxFor? c.name | throw <| IO.userError s!"Missing {c.name}"
      unless m.module == target && env.header.moduleNames[idx.toNat]! == target && !seen.contains c.name do
        throw <| IO.userError s!"Conflicting owner of {c.name}, expected {target}"
      seen := seen.insert c.name
  for (n, _) in source do
    unless seen.contains n do throw <| IO.userError s!"Missing original declaration {n}"
  IO.println s!"Verified {seen.size} unique owners, including {source.size} original declarations."
  IO.println s!"Verified identical types and proofs for {aux.size} generated simplifier lemmas."
