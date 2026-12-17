module

import Lean
import Lean.Util.FoldConsts

/-!
Silmaril's check of the public names and proof paths in
[Neel Krishnaswami's](../../../NOTICES/KrishnaswamiSSA/README.md)
`f103e7f4` soundness increment. Use [ClosureAudit](../krishnaswami/ClosureAudit.lean)
for all transitive axiom dependencies.
-/

open Lean

private def root := `Silmaril.SSA.KrishnaswamiLocalEnds
private def api := `SSA.Vf103e7f4

private def groups : List (Name × List Name) :=
  [(`Thread.PoolLocalEnds.Thms,
    [`Sys.acc_of_not_div, `SC.Pool.safeDTot_of_local_runs, `SC.Pool.TotCl.safeDTot_of_local,
     `SC.Pool.not_hasStart_cell, `SC.Pool.TotCl.bot_of_not_hasStart, `SC.Pool.not_safeDTot_bot]),
   (`Thread.PoolStartPart.Thms, [`SC.Pool.HasStart.of_join]),
   (`Conc.EqPoolRunsFork.Defs, [`Ref.CTotEndsS]),
   (`Conc.EqPoolRunsFork.Thms,
    [`Ref.cTotEndsS_of_ends, `Ref.forkFirst_endsS, `Ref.forkPast_endsS,
     `Ref.poolLawRuns_forkFirst_endsS, `Ref.poolLawRuns_forkPast_endsS,
     `Ref.poolLawRuns_forkFirst_ends, `Ref.poolLawRuns_forkPast_ends]),
   (`Conc.TotClSound.Thms,
    [`Ref.scTotCl_local_endsS, `Ref.poolTotLaws_totCl, `Ref.satOrderIn_totCl_ofPool]),
   (`Std.TotCl.Thms,
    [`SC.Std.satOrderIn_totCl_std, `SC.Std.CDerOn.sound_std_totCl, `SC.Std.CDerOn.regT_std_totCl,
     `SC.Std.sem_pt_star_pt, `SC.Std.not_hasStart_std, `SC.Std.totCl_bot_no_start_std])]

private def owners (env visible : Environment) : IO Unit := do
  let mut expected : Std.HashMap Name Name := {}
  for (owner, names) in groups do
    for n in names do expected := expected.insert (api ++ n) (root ++ owner)
  let mut mapped : NameHashSet := {}
  for line in ← IO.FS.lines "tests/ssa/local-ends/names.tsv" do
    let [source, dest] := line.splitOn "\t" | throw <| IO.userError "Invalid row"
    let n := dest.toName
    unless expected.contains n && n.replacePrefix api `SSA == source.toName &&
        !mapped.contains n do throw <| IO.userError s!"Invalid mapping for {n}"
    mapped := mapped.insert n
  unless expected.size == 24 && mapped.size == 24 do throw <| IO.userError "Incomplete map"
  let mut seen : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if let some owner := expected[c.name]? then
        let kind := if c.name == api ++ `Ref.CTotEndsS then c.isDefinition else c.isTheorem
        unless kind && owner == m.module && (visible.find? c.name).isSome &&
            env.getModuleIdxFor? c.name == env.getModuleIdx? owner && !seen.contains c.name do
          throw <| IO.userError s!"Invalid owner or kind of {c.name} in {m.module}"
        seen := seen.insert c.name
      else if root.isPrefixOf m.module && !c.name.isInternal then
        throw <| IO.userError s!"Unlisted public declaration {c.name}"
  unless seen.size == 24 do throw <| IO.userError "Incomplete public API"
  IO.println "Verified 24 distinct names and their public owners."

/-- Remove exactly the historical all-parts premise. It cannot occur in the rest
of the type, so instantiation just reindexes the outer bound variables. -/
private def removePremise : Expr → Option Expr
  | .forallE n t b bi =>
    if t.isAppOf `SSA.Vaa55df56.Ref.TotClLocalEnds then
      if b.hasLooseBVar 0 then none else some (b.instantiate1 (.sort .zero))
    else (removePremise b).map (fun r => .forallE n t r bi)
  | _ => none

private def historical (env : Environment) : IO Unit := do
  let stronger := [`Ref.poolTotLaws_totCl, `Ref.satOrderIn_totCl_ofPool,
    `SC.Std.satOrderIn_totCl_std, `SC.Std.CDerOn.sound_std_totCl, `SC.Std.CDerOn.regT_std_totCl]
  for n in stronger ++ [`Ref.poolLawRuns_forkFirst_ends, `Ref.poolLawRuns_forkPast_ends] do
    let some old := env.find? (`SSA.Vaa55df56 ++ n) | throw <| IO.userError s!"Missing old {n}"
    let some new := env.find? (api ++ n) | throw <| IO.userError s!"Missing new {n}"
    let some t := if stronger.contains n then removePremise old.type else some old.type
      | throw <| IO.userError s!"Missing or dependent local termination premise in {n}"
    unless old.isTheorem && new.isTheorem && old.levelParams == new.levelParams && t == new.type do
      throw <| IO.userError s!"Other change to the type of {n}"
  IO.println "Verified five hypothesis removals and two unchanged fork signatures."

/-- Check dependencies in types and bodies, including those behind plain imports. -/
private def soundness (env : Environment) : IO Unit := do
  let mut todo := #[api ++ `SC.Std.CDerOn.regT_std_totCl]
  let mut seen : NameHashSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
    for dep in c.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  for n in [`SSA.Vaa55df56.Ref.CDerOn.soundIn_totCl, `SSA.SC.Pool.TotCl.not_divAt,
      api ++ `Ref.CTotEndsS, api ++ `SC.Pool.HasStart.of_join,
      api ++ `Ref.poolLawRuns_forkFirst_endsS, api ++ `Ref.poolLawRuns_forkPast_endsS,
      api ++ `SC.Pool.TotCl.safeDTot_of_local, api ++ `Proofs.Sys.acc_of_not_div] do
    unless seen.contains n do throw <| IO.userError s!"Missing soundness dependency {n}"
  if seen.contains `SSA.Vaa55df56.Ref.TotClLocalEnds then
    throw <| IO.userError "Soundness still depends on the all-parts hypothesis"
  IO.println "Verified the fitting-start dependencies of standard region soundness."

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let imports : Array Import := #[{module := root ++ `Thms}]
  let env ← importModules imports {} (level := .private)
  owners env (← importModules imports {} (level := .exported))
  historical env
  soundness env
