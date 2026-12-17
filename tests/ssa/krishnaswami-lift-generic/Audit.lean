module

import Lean
import Lean.Util.FoldConsts

/-! Check all public owners and transitive axioms of the additional
generic rules of Neel Krishnaswami's *ssa-v2*. Run from the project root. -/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiLift.Generic
private def proofs := `Silmaril.Proofs.SSA.KrishnaswamiLift.Generic
private def version := `SSA.V2cf150ea
private def ref := version ++ `Ref

private def names (env : Environment) : IO NameHashSet := do
  let mut required : NameHashSet := {}
  for line in ← IO.FS.lines "tests/ssa/krishnaswami-lift-generic/names.tsv" do
    let [src, dst] := line.splitOn "\t" | throw <| IO.userError "Expected two name columns"
    let n := dst.toName
    unless (`SSA).isPrefixOf src.toName && n == src.toName.replacePrefix `SSA version &&
        !required.contains n do
      throw <| IO.userError s!"Invalid name mapping for {src}"
    required := required.insert n
  unless required.size == 211 do throw <| IO.userError "Incomplete prefix table"
  for (n, count) in [(`CCtxDer, 41), (`GenReg, 4), (`GenLab, 3)] do
    let some (.inductInfo info) := env.find? (ref ++ n) | throw <| IO.userError s!"Expected inductive {n}"
    unless info.ctors.length == count do throw <| IO.userError s!"Unexpected constructor list for {n}"
    for c in info.ctors do required := required.insert c
  -- These source lemmas use the family prefix without a more specific row.
  for n in [`CJudg.Gen.mono, `GenReg.mono, `GenReg.toMode, `GenReg.subEffect, `GenReg.conseq,
      `GenReg.narrow, `GenLab.mono, `GenLab.toMode, `GenLab.sub, `GenLab.narrow] do
    required := required.insert (ref ++ n)
  unless required.size == 255 do throw <| IO.userError "Incomplete source inventory"
  for n in [`CCtxDer.toPrevious, `CCtxDer.ofPrevious, `CDer.toPrevious, `CEq.toPrevious,
      `GenReg.iff_previous, `GenLab.iff_previous, `CJudg.Gen.iff_previous] do
    required := required.insert (ref ++ n)
  return required

private def owners (env : Environment) : IO Unit := do
  let required ← names env
  let mut shared : Std.HashMap Name Name := {}
  for n in [`CDer, `CDerOn, `CEq, `CStep] do
    shared := shared.insert (`SSA.V60339516.Ref ++ n) `Silmaril.SSA.KrishnaswamiPartialRo.Conc.Rules.Defs
  let mut seen : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      let n := c.name
      unless required.contains n || shared.contains n do continue
      let proper := match shared[n]? with
        | some owner => m.module == owner
        | none => api.isPrefixOf m.module
      unless proper && !seen.contains n && (env.find? n).isSome do
        throw <| IO.userError s!"Unexpected owner or visibility for {n}"
      seen := seen.insert n
  unless seen.size == required.size + shared.size do
    throw <| IO.userError "Missing a public declaration"
  IO.println s!"Checked {required.size} new and {shared.size} shared public owners."

private def audit (env : Environment) : IO Unit := do
  let mut todo := #[]
  let mut modules := 0
  let mut count := 0
  for m in env.header.modules, data in env.header.moduleData do
    unless api.isPrefixOf m.module || proofs.isPrefixOf m.module do continue
    unless m.importAll && m.hasData && data.isModule do
      throw <| IO.userError s!"Missing private data for {m.module}"
    modules := modules + 1
    for dep in data.imports do
      if (`Silmaril.Proofs).isPrefixOf dep.module then
        unless !dep.isExported && proofs.isPrefixOf dep.module do
          throw <| IO.userError s!"Unexpected proof import {dep.module}"
    for c in data.constants do
      if c.isAxiom then throw <| IO.userError s!"New axiom {c.name}"
      count := count + 1
      todo := todo.push c.name
      for dep in c.getUsedConstantsAsSet do todo := todo.push dep
  unless modules == 42 do throw <| IO.userError s!"Unexpected module count {modules}"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw <| IO.userError s!"Unknown constant {n}"
    if c.isAxiom && !allowed.contains n then throw <| IO.userError s!"Unexpected axiom {n}"
    for dep in c.getUsedConstantsAsSet do todo := todo.push dep
  IO.println s!"Checked {count} constants in {modules} modules and {seen.size} transitive names."
  IO.println s!"Transitive axioms are {allowed.filter seen.contains}."

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let imports : Array Import := #[{ module := api ++ `Thms }]
  owners (← importModules imports {} (level := .exported))
  audit (← importModules imports {} (level := .private))
