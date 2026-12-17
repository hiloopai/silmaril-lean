module

import Lean
import Lean.Util.FoldConsts

/-! Independent public name, statement and proof checks for
[Neel Krishnaswami's 8360033b induction](../../../docs/ssa/ssa-v2/krishnaswami-sound-in.md). -/

open Lean

private def root := `Silmaril.SSA.KrishnaswamiSoundIn
private def proofs := `Silmaril.Proofs.SSA.KrishnaswamiSoundIn
private def api := `SSA.V8360033b
private def old := `SSA.Va743ddf4.Ref.CDerOn
private def callers := [`sound, `sound_ra, `sound_ra_byThread]

private def get (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
  return c

-- Compare under identical binder positions, so de Bruijn indices agree.
private def changedPremises : Expr → Expr → IO (List Name)
  | .forallE _ t₁ b₁ i₁, .forallE n t₂ b₂ i₂ => do
    unless i₁ == i₂ do throw <| IO.userError s!"Changed binder kind at {n}"
    let rest ← changedPremises b₁ b₂
    return if t₁ == t₂ then rest else n.eraseMacroScopes :: rest
  | a, b => do
    unless a == b do throw <| IO.userError "Changed conclusion"
    return []

private def owners (env : Environment) : IO Unit := do
  let mut expected : Std.HashMap Name Name := {}
  for line in (← IO.FS.lines "docs/ssa/ssa-v2/sound-in-names.tsv")[1:] do
    let [source, dst, srcMod] := line.splitOn "\t" | throw <| IO.userError "Bad name row"
    let n := dst.toName
    unless n == source.toName.replacePrefix `SSA api && !expected.contains n do
      throw <| IO.userError s!"Invalid name row for {n}"
    let c ← get env n
    let isSound := (api ++ `Ref.CDerOn).isPrefixOf n
    let srcStem := if n == api ++ `Ref.CDerOn.sound_ra then `RA.SafetyRunsErase
      else if n == api ++ `Ref.CDerOn.sound_ra_byThread then `RA.SafetyInstOrder
      else `SC.Conc.SoundRunsOrder
    unless srcMod.toName == `SSA ++ srcStem do throw <| IO.userError s!"Wrong source for {n}"
    let stem := if isSound then srcStem else `SC.Conc.TotalMode
    let defs := ["SafeT", "ValidT", "ToRunsPart", "SatOrderIn", "DetSoundOrderIn"]
    let leaf := if defs.contains n.getString! then `Defs else `Thms
    expected := expected.insert n (root ++ stem ++ leaf)
    if isSound then
      let orig := old ++ Name.mkSimple n.getString!
      let before ← get env orig
      expected := expected.insert orig (`Silmaril.SSA.KrishnaswamiEqEffect ++ srcStem ++ `Thms)
      let changes ← changedPremises before.type c.type
      let wanted := if n == api ++ `Ref.CDerOn.soundIn then [`hLaw, `hDet, `h𝒮] else []
      unless before.levelParams == c.levelParams && changes == wanted do
        throw <| IO.userError s!"Unexpected signature comparison at {n}: {changes}"
  let mut seen : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if let some owner := expected[c.name]? then
        unless m.module == owner && !seen.contains c.name do
          throw <| IO.userError s!"Unexpected owner for {c.name} in {m.module}, expected {owner}"
        seen := seen.insert c.name
  unless expected.size == 24 && seen.size == expected.size do throw <| IO.userError "Missing rows"
  IO.println "24 unique public owners. Only soundIn changes type among the four shared names."

private def requireDeps (env : Environment) (n : Name) (deps : List Name) : IO Unit := do
  let c ← get env n
  let some v := c.value? true | throw <| IO.userError s!"Missing body for {n}"
  let used := v.getUsedConstants
  for d in deps do
    unless used.contains d do throw <| IO.userError s!"{n} must use {d}"

private def checkBodies (env : Environment) : IO Unit := do
  let pub := api ++ `Ref.CDerOn
  let impl := api ++ `Ref.Proofs.CDerOn
  for n in `soundIn :: callers do requireDeps env (pub ++ n) [impl ++ n]
  requireDeps env (impl ++ `soundIn) [old ++ `induction_step, api ++ `Ref.CJudg.SemIn.validT]
  for n in callers do
    let induction := if n == `sound then impl else pub
    let adapters := [`satOrderIn, `detSoundOrderIn, `toRunsPart].map
      (fun k => api ++ `Ref.Safety.Moded.ToRuns ++ k)
    requireDeps env (impl ++ n) ((induction ++ `soundIn) :: adapters)
  IO.println "All three callers use the new induction and its three adapters."

private def audit (env : Environment) : IO Unit := do
  let mut todo := #[]
  for m in env.header.modules, data in env.header.moduleData do
    unless root.isPrefixOf m.module || proofs.isPrefixOf m.module do continue
    unless m.importAll && m.hasData && data.isModule do
      throw <| IO.userError s!"Missing private data for {m.module}"
    for dep in data.imports do
      if (`Silmaril.Proofs).isPrefixOf dep.module &&
          (!proofs.isPrefixOf dep.module || dep.isExported) then
        throw <| IO.userError s!"Unexpected proof import {dep.module}"
    todo := todo ++ data.constants.map (·.name)
  let count := todo.size
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let c ← get env n
    if c.isAxiom && !allowed.contains n then throw <| IO.userError s!"Unexpected axiom {n}"
    for dep in c.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  IO.println s!"{count} local constants, {seen.size} in the closure. Axioms {allowed.filter seen.contains}."

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let imports := #[{module := root ++ `Thms : Import}]
  owners (← importModules imports {} (level := .exported))
  let env ← importModules imports {} (level := .private)
  checkBodies env
  audit env
