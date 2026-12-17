module

import Lean
import Lean.Util.FoldConsts

/-! Silmaril audit of Neel Krishnaswami's SC/Std results at 2cf150ea.
Read the private import closure as well as the public view of the same headers. -/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiLift.SC.Std
private def proofs := `Silmaril.Proofs.SSA.KrishnaswamiLift.SC.Std

private def mapped (env visible : Environment) : IO NameHashSet := do
  let mut names : NameHashSet := {}
  for line in ← IO.FS.lines "tests/ssa/krishnaswami-lift-std/names.tsv" do
    let [src, dst] := line.splitOn "\t" | throw <| IO.userError "Expected two names"
    let n := dst.toName
    unless (`SSA.SC.Std).isPrefixOf src.toName &&
        n == src.toName.replacePrefix `SSA `SSA.V2cf150ea && !names.contains n do
      throw <| IO.userError s!"Invalid or repeated mapping for {src}"
    let some v := visible.find? n | throw <| IO.userError s!"Missing public name {n}"
    let some c := env.find? n | throw <| IO.userError s!"Missing private data for {n}"
    let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"Missing owner of {n}"
    let owner := env.header.moduleNames[idx.toNat]!
    unless v.type == c.type && c.isTheorem && api.isPrefixOf owner && owner.getString! == "Thms" do
      throw <| IO.userError s!"Expected a header theorem for {src}"
    names := names.insert n
  unless names.size == 82 do throw <| IO.userError "Incomplete SC/Std map"
  return names

private def checkImports (env : Environment) (prefixName : Name) : IO Unit := do
  let dir := System.FilePath.mk (prefixName.toString.replace "." "/")
  forEachModuleInDir dir fun suffix => do
    unless (env.getModuleIdx? (prefixName ++ suffix)).isSome do
      throw <| IO.userError s!"Unreachable module {prefixName ++ suffix}"

/-- Lean materializes these equation and simp lemmas for historical definitions on demand.
Compare every occurrence with the kernel record, including the proof body. -/
private def generated (n : Name) : Bool :=
  ((`SSA.Ren.lift).isPrefixOf n || (`SSA.Comp.incl).isPrefixOf n) &&
    (n.getString!.startsWith "eq_" || n.getString!.startsWith "congr_eq_") ||
  [`SSA.Designated.Ref.heldA.congr_simp, `SSA.Designated.Ref.lockA.congr_simp,
    `SSA.Designated.Ref.cellA.congr_simp].contains n

/-- Verify ownership against every module record, including historical imports. -/
private def owners (env : Environment) (names : NameHashSet) : IO (Array Name) := do
  let mut expected : NameMap Name := {}
  let mut aux : NameHashSet := {}
  let mut roots := #[]
  for m in env.header.modules, data in env.header.moduleData do
    unless api.isPrefixOf m.module || proofs.isPrefixOf m.module do continue
    unless m.importAll && m.hasData && data.isModule do
      throw <| IO.userError s!"Incomplete private data for {m.module}"
    for i in data.imports do
      if (`Silmaril.Proofs).isPrefixOf i.module &&
          (!proofs.isPrefixOf i.module || (api.isPrefixOf m.module && i.isExported)) then
        throw <| IO.userError s!"Unexpected proof import {i.module}"
    for c in data.constants do
      if api.isPrefixOf m.module && (`SSA.V2cf150ea.SC.Std).isPrefixOf c.name &&
          c.isTheorem && !names.contains c.name then
        throw <| IO.userError s!"Unmapped header theorem {c.name}"
      if proofs.isPrefixOf m.module && generated c.name then
        aux := aux.insert c.name
      else
        expected := expected.insert c.name m.module
      roots := roots.push c.name
  let mut seen : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if aux.contains c.name then
        let some orig := env.find? c.name | throw <| IO.userError s!"Missing {c.name}"
        unless c.isTheorem && orig.isTheorem && c.levelParams == orig.levelParams &&
            Kernel.isDefEqGuarded env {} c.type orig.type do
          throw <| IO.userError s!"Inconsistent generated lemma {c.name} in {m.module}"
        let some value := c.value? true | throw <| IO.userError s!"Missing proof of {c.name}"
        if orig.value? true != some value then
          let .ok type := Kernel.check env {} value
            | throw <| IO.userError s!"Invalid generated proof of {c.name}"
          unless Kernel.isDefEqGuarded env {} type orig.type do
            throw <| IO.userError s!"Wrong generated proof type for {c.name}"
        for dep in c.getUsedConstantsAsSet do roots := roots.push dep
      let some owner := expected.find? c.name | continue
      unless m.module == owner && !seen.contains c.name &&
          env.getModuleIdxFor? c.name == env.getModuleIdx? owner do
        throw <| IO.userError s!"Conflicting ownership of {c.name}"
      seen := seen.insert c.name
  IO.println s!"Unique owners for {seen.size} constants, including {names.size} mapped theorems."
  IO.println s!"Compared all copies of {aux.size} generated historical lemmas."
  return roots

/-- Traverse dependencies of types and proof bodies, including non-exported lemmas. -/
private def axiomsUsed (env : Environment) (roots : Array Name) : IO Unit := do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut todo := roots
  let mut seen : NameHashSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw <| IO.userError s!"Missing dependency {n}"
    if c.isAxiom && !allowed.contains n then throw <| IO.userError s!"Unexpected axiom {n}"
    for dep in c.getUsedConstantsAsSet do todo := todo.push dep
  IO.println s!"Transitive axioms {allowed.filter seen.contains}"

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := #[{ module := api ++ `Thms : Import }]
  let env ← importModules roots {} (level := .private)
  let visible ← importModules roots {} (level := .exported)
  checkImports env api
  checkImports env proofs
  let names ← mapped env visible
  axiomsUsed env (← owners env names)
