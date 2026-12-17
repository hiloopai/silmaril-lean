module

import Lean
import Lean.Util.FoldConsts

/-!
Check the public owners, historical renames and transitive axioms in
[Neel Krishnaswami's SC total-mode switch](../../../docs/ssa/ssa-v2/krishnaswami-total-mode-sc.md).
Pass `Client` to include the separately compiled examples.
-/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiTotalMode.SC
private def proofs := `Silmaril.Proofs.SSA.KrishnaswamiTotalMode.SC
private def version := `SSA.TotalMode
private def get (e : Environment) (n : Name) : IO ConstantInfo := do
  let some c := e.find? n | throw <| IO.userError s!"Missing {n}"
  return c

-- These kernel names remain usable independently of the new facade.
private def historical : List (Name × Name × Name) :=
  let j := `SSA.Vff77e904.Ref.CJudg
  let a := `Silmaril.SSA.KrishnaswamiStep2.Conc
  let d := `SSA.Va743ddf4.Ref.CDerOn
  let b := `Silmaril.SSA.KrishnaswamiEqEffect.SC
  let s := `SSA.Va743ddf4.SC.Std.CDerOn
  [(`Ref.CJudg.SafeLvl, j ++ `Safe, a ++ `JudgSemRuns.Defs),
   (`Ref.CJudg.ValidLvl, j ++ `Valid, a ++ `SoundRunsOrder.Defs),
   (`Ref.CJudg.SemLvl, j ++ `Sem, a ++ `SoundRunsOrder.Defs),
   (`Ref.CJudg.SafeByThread.safeLvl, j ++ `SafeByThread.safe, a ++ `JudgSemRuns.Thms),
   (`Ref.CJudg.SemIn.validLvl, j ++ `SemIn.valid, a ++ `SoundRunsOrder.Thms),
   (`Ref.CJudg.SemLvl.valid, j ++ `Sem.valid, a ++ `SoundRunsOrder.Thms),
   (`Ref.CDerOn.sound_lvl, `SSA.V8360033b.Ref.CDerOn.sound,
     `Silmaril.SSA.KrishnaswamiSoundIn.SC.Conc.SoundRunsOrder.Thms),
   (`Ref.CDerOn.sem_pool_lvl, d ++ `sem_pool, b ++ `Conc.SoundRunsOrder.Thms),
   (`Ref.CDerOn.regT_valid_lvl, d ++ `regT_valid, b ++ `Conc.SoundRunsOrder.Thms),
   (`SC.Std.CDerOn.sound_std_lvl, s ++ `sound_std, b ++ `Std.DetConv.Thms),
   (`SC.Std.CDerOn.sound_std_ofLaws_lvl, s ++ `sound_std_ofLaws, b ++ `Std.SoundRunsOrder.Thms),
   (`SC.Std.CDerOn.sound_std_ofLaws_ofConv_lvl, s ++ `sound_std_ofLaws_ofConv, b ++ `Std.DetOrder.Thms),
   (`SC.Std.CDerOn.sound_std_ofDet_lvl, s ++ `sound_std_ofDet, b ++ `Std.SoundRunsOrderLaws.Thms),
   (`SC.Std.CDerOn.sound_std_ofConv_lvl, s ++ `sound_std_ofConv, b ++ `Std.SoundRunsOrderLaws.Thms)]

private def shared : List (Name × Name) :=
  [(`SSA.Vff77e904.Ref.CJudg, `KrishnaswamiStep2.Conc.Rules.Defs),
   (`SSA.Vff77e904.Ref.CEffAlg, `KrishnaswamiStep2.Conc.EffAlg.Defs),
   (`SSA.Vff77e904.Ref.CJudg.Eff, `KrishnaswamiStep2.Conc.SoundOrder.Defs),
   (`SSA.Va743ddf4.Ref.CDerOn, `KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaRules.Defs),
   (`SSA.SC.Pool.TotCl, `KrishnaswamiTotalClosures.Thread.PoolTotBelow.Defs),
   (`SSA.Ref.scTotCl, `KrishnaswamiTotalClosures.Conc.TotBelow.Defs),
   (`SSA.V8360033b.Ref.CJudg.SafeT, `KrishnaswamiSoundIn.SC.Conc.TotalMode.Defs),
   (`SSA.Vaa55df56.Ref.CDerOn.soundIn_totCl, `KrishnaswamiTotalSound.Conc.TotClSound.Thms),
   (`SSA.Vaa55df56.SC.Std.CDerOn.sound_std_totCl, `KrishnaswamiTotalSound.Std.TotCl.Thms),
   (`SSA.Vf103e7f4.SC.Std.CDerOn.sound_std_totCl, `KrishnaswamiLocalEnds.Std.TotCl.Thms)]

private def owners (pub e : Environment) : IO Unit := do
  let mut expected : Std.HashMap Name Name := {}
  let defs := [`Safe, `Valid, `Sem, `SafeLvl, `ValidLvl, `SemLvl].map (version ++ `Ref.CJudg ++ ·)
  for row in ← IO.FS.lines "tests/ssa/krishnaswami-total-mode-sc/names.tsv" do
    let [x, y] := row.splitOn "\t" | throw <| IO.userError "Expected two name columns"
    let n := y.toName
    unless (`SSA).isPrefixOf x.toName && n == x.toName.replacePrefix `SSA version &&
        !expected.contains n do throw <| IO.userError s!"Invalid mapping for {n}"
    let c ← get e n
    unless (if defs.contains n then c.isDefinition else c.isTheorem) do
      throw <| IO.userError s!"Wrong declaration kind for {n}"
    let stem ←
      if defs.contains n then pure `Defs
      else if (version ++ `Ref.CJudg).isPrefixOf n then pure `Judg.Thms
      else if (version ++ `Ref.CDerOn).isPrefixOf n then pure `Sound.Thms
      else if (version ++ `SC.Std.CDerOn).isPrefixOf n then pure `Thms
      else throw <| IO.userError s!"Outside the SC map: {n}"
    expected := expected.insert n (api ++ stem)
  unless expected.size == 32 && defs.all expected.contains do
    throw <| IO.userError "Incomplete SC overlay"
  for (n, orig, owner) in historical do
    unless expected.contains (version ++ n) do throw <| IO.userError s!"Missing rename {n}"
    let a ← get e (version ++ n)
    let b ← get e orig
    unless a.levelParams == b.levelParams && Kernel.isDefEqGuarded e {} a.type b.type do
      throw <| IO.userError s!"Changed historical signature {n}"
    if a.isDefinition then
      let us := a.levelParams.map mkLevelParam
      unless Kernel.isDefEqGuarded e {} (mkConst a.name us) (mkConst b.name us) do
        throw <| IO.userError s!"Changed historical definition {n}"
    expected := expected.insert orig owner
  for (n, owner) in shared do expected := expected.insert n (`Silmaril.SSA ++ owner)
  let mut seen : NameHashSet := {}
  for m in pub.header.modules, data in pub.header.moduleData do
    for c in data.constants do
      if let some owner := expected[c.name]? then
        unless pub.contains c.name && owner == m.module && !seen.contains c.name do
          throw <| IO.userError s!"Unexpected owner for {c.name} in {m.module}"
        seen := seen.insert c.name
      else if api.isPrefixOf m.module && version.isPrefixOf c.name &&
          !c.name.getString!.startsWith "match_" then
        throw <| IO.userError s!"Unmapped public name {c.name}"
  unless seen.size == expected.size do throw <| IO.userError "Missing public owner"
  IO.println s!"{seen.size} unique owners, including {historical.length} verified renames."

private def closure (e : Environment) (roots : Array Name) : IO NameHashSet := do
  let mut todo := roots
  let mut seen : NameHashSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let c ← get e n
    if c.isAxiom && ![`propext, `Classical.choice, `Quot.sound].contains n then
      throw <| IO.userError s!"Unapproved axiom {n}"
    if c.isUnsafe then throw <| IO.userError s!"Unsafe constant {n}"
    for dep in c.getUsedConstantsAsSet do todo := todo.push dep
    if let .inductInfo i := c then todo := todo ++ i.ctors.toArray
    if let .recInfo r := c then
      for rule in r.rules do todo := todo ++ rule.rhs.getUsedConstants
  return seen

private def audit (e : Environment) (client : Bool) : IO Unit := do
  let mut roots := #[]
  let mut modules := 0
  for m in e.header.modules, data in e.header.moduleData do
    unless api.isPrefixOf m.module || proofs.isPrefixOf m.module ||
        (client && m.module == `Client) do continue
    unless m.hasData && m.importAll && data.isModule do
      throw <| IO.userError s!"Missing private data for {m.module}"
    modules := modules + 1
    for i in data.imports do
      if (`Silmaril.Proofs).isPrefixOf i.module && (i.isExported || !proofs.isPrefixOf i.module) then
        throw <| IO.userError s!"Unexpected proof import {i.module}"
    for c in data.constants do
      if c.isAxiom then throw <| IO.userError s!"New axiom {c.name}"
      roots := roots.push c.name
      for dep in c.getUsedConstantsAsSet do roots := roots.push dep
  unless modules == (if client then 6 else 5) do throw <| IO.userError "Missing module"
  let seen ← closure e roots
  let axioms := [`propext, `Classical.choice, `Quot.sound].filter seen.contains
  IO.println s!"{modules} modules, {seen.size} reachable names, axioms {axioms}."
  let modern ← closure e #[version ++ `SC.Std.CDerOn.regT_std]
  for n in [version ++ `Ref.CDerOn.sound, version ++ `Ref.CDerOn.sem_pool,
      `SSA.Vf103e7f4.SC.Std.satOrderIn_totCl_std, `SSA.Vaa55df56.Ref.CDerOn.soundIn_totCl,
      `SSA.V8360033b.Ref.CDerOn.soundIn, version ++ `Ref.CJudg.semIn_scRunsTotCl] do
    unless modern.contains n do throw <| IO.userError s!"Missing hereditary dependency {n}"
  for n in [`SSA.Vaa55df56.Ref.TotClLocalEnds, `SSA.Va743ddf4.SC.Std.CDerOn.sound_std] do
    if modern.contains n then throw <| IO.userError s!"Unexpected historical dependency {n}"
  let closed ← closure e #[version ++ `SC.Std.CDerOn.run_tripleTotal_below_std_noUnif]
  for n in [version ++ `SC.Std.CDerOn.run_tripleTotal_below_std, version ++ `SC.Std.CDerOn.sound_std,
      `SSA.SC.CEqRegRuns.totCl, `SSA.SC.Std.scTotCl_run_tripleTotal_std] do
    unless closed.contains n do throw <| IO.userError s!"Missing scheduler dependency {n}"
  if client then
    for (oldVersion, suffix) in [(`SSA.Va743ddf4, `SC.Std.CDerOn.run_tripleTotal_below_std),
        (`SSA.V48b69ab8, `SC.Std.CDerOn.run_tripleTotal_below_std_noUnif)] do
      let old ← get e (oldVersion ++ suffix)
      let new ← get e (version ++ suffix)
      if closed.contains old.name || !Kernel.isDefEqGuarded e {} new.type old.type then
        throw <| IO.userError s!"Check the changed proof of {suffix}"

public def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["Client"] do throw <| IO.userError "Expected [Client]"
  initSearchPath (← findSysroot)
  let imports : Array Import := #[{ module := api ++ `Thms }]
  let pub ← importModules imports {} (level := .exported)
  let client := !args.isEmpty
  let imports := if client then imports.push {module := `Client} else imports
  let e ← importModules imports {} (level := .private)
  owners pub e
  audit e client
