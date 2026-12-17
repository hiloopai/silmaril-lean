module

import Silmaril.SSA.KrishnaswamiJudgRuns.Thms
meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Check ownership of Neel Krishnaswami’s judgment rules and audit their proof
dependencies, including opaque bodies hidden by ordinary imports. -/

open Lean

run_cmd do
  let api := `Silmaril.SSA.KrishnaswamiJudgRuns
  let proofs := `Silmaril.Proofs.SSA.KrishnaswamiJudgRuns
  let env ← importModules #[{module := api ++ `Thms}] {} (level := .private)
  for topic in [api, proofs] do
    forEachModuleInDir (topic.toString.replace "." "/") fun suffix => do
      unless (env.getModuleIdx? (topic ++ suffix)).isSome do
        throwError "Missing module {topic ++ suffix}"
  let checkOwner := fun (name owner : Name) => do
    let some idx := env.getModuleIdxFor? name | throwError "Missing declaration {name}"
    unless some idx == env.getModuleIdx? owner do throwError "{owner} does not own {name}"
  let checkAlias := fun (spelling target : Name) => do
    let actual ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent spelling)
    unless actual == target do throwError "{spelling} resolves to {actual}, expected {target}"
  let owners : List (Name × List Name) := [
    (`JudgSemRuns.Defs, [`SSA.Ref.CJudg.SafeRuns, `SSA.Ref.CJudg.ValidRuns]),
    (`JudgSemRuns.Thms, [`SSA.Ref.CJudg.Safe.safeRuns, `SSA.Ref.CJudg.Valid.validRuns,
      `SSA.Ref.CJudg.safeIn_scRuns]),
    (`EqCongRuns.Thms, [`SSA.SC.CEqRegRuns.op, `SSA.SC.CEqRegRuns.opFresh,
      `SSA.SC.CEqRegRuns.observe, `SSA.SC.CEqRegRuns.join, `SSA.SC.CEqRegRuns.detach,
      `SSA.SC.CEqRegRuns.newlock, `SSA.SC.CEqRegRuns.acquire, `SSA.SC.CEqRegRuns.release,
      `SSA.SC.CEqRegRuns.destroy, `SSA.SC.CEqRegRuns.fork]),
    (`EqEffRuns.Defs, [`SSA.SC.EqSemRuns.KeepsEffAt, `SSA.SC.EqSemRuns.KeepsEff]),
    (`EqEffRuns.Thms, [`SSA.SC.EqSemRuns.keepsEff_iff, `SSA.SC.EffAt.of_eq_at_runs,
      `SSA.SC.CEffReg.of_eq_at_runs, `SSA.SC.EffAt.of_eq_runs, `SSA.SC.CEffReg.of_eq_runs,
      `SSA.SC.CEffLab.of_eq_runs]),
    (`EqLawSatRuns.Defs, [`SSA.SC.EqSemRuns.Sat]),
    (`EqLawSatRuns.Thms, [`SSA.SC.EqSemRuns.Sat.mono]),
    (`EqSafeRuns.Defs, [`SSA.SC.EqSemRuns.ofValid]),
    (`EqSafeRuns.Thms, [`SSA.SC.EqSemRuns.ofValid_sat, `SSA.SC.EqSemRuns.ofValid_detSound,
      `SSA.SC.EqSemRuns.ofValid_unif])]
  let mut names : NameHashSet := {}
  for (owner, decls) in owners do
    for n in decls do
      if names.contains n then throwError "Repeated name {n}"
      names := names.insert n
      checkOwner n (api ++ `Conc ++ owner)
      checkAlias (n.replacePrefix `SSA `SSA.Designated) n
  unless names.size == 29 do throwError "Incomplete inventory"
  checkOwner `SSA.RunOrder.Ref.CLaw `Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqLaw.Thms
  checkOwner `SSA.Specified.Ref.CJudg.SafeIn `Silmaril.SSA.KrishnaswamiOpSpecs.Conc.Judg.Thms
  checkOwner `SSA.Specified.Ref.scRunsSafety `Silmaril.SSA.KrishnaswamiOpSpecs.Conc.SafetyRuns.Thms
  checkOwner `SSA.Ref.supports_dagger_of `Silmaril.SSA.KrishnaswamiFixUnifRuns.Conc.EqUnifRuns.Thms
  checkOwner `SSA.SC.CEqRegRuns `Silmaril.SSA.RunCong.EqSemRunsRules.Defs
  checkOwner `SSA.Designated.Ref.CJudg.Eff `Silmaril.SSA.KrishnaswamiDesignations.Conc.JudgSem.Defs
  -- Check the actual references, even when historical readings reduce alike.
  for (name, target) in [(`SSA.SC.EqSemRuns.Sat, `SSA.RunOrder.Ref.CLaw),
      (`SSA.Ref.CJudg.safeIn_scRuns, `SSA.Specified.Ref.CJudg.SafeIn),
      (`SSA.Ref.CJudg.safeIn_scRuns, `SSA.Specified.Ref.scRunsSafety),
      (`SSA.Ref.CJudg.ValidRuns, `SSA.Designated.Ref.CJudg.Eff)] do
    let some c := env.find? name | throwError "Missing declaration {name}"
    unless c.getUsedConstantsAsSet.contains target do throwError "{name} does not use {target}"
  -- The concrete pool instance belongs only to the client.
  if (env.getModuleIdx? `Silmaril.SSA.KrishnaswamiLoopRuns.Conc.EqPoolRuns.Thms).isSome then
    throwError "Unexpected dependency on the pool instance"
  let mut pending := #[]
  for m in env.header.modules, data in env.header.moduleData do
    unless api.isPrefixOf m.module || proofs.isPrefixOf m.module do continue
    unless m.importAll && m.hasData && data.isModule do throwError "Incomplete {m.module}"
    for dep in data.imports do
      if dep.isExported && (`Silmaril.Proofs).isPrefixOf dep.module then
        throwError "{m.module} exposes {dep.module}"
    for c in data.constants do pending := pending.push c.name
  let count := pending.size
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some c := env.find? name | throwError "Missing dependency {name}"
    if c.isAxiom && !allowed.contains name then throwError "Forbidden axiom {name}"
    for dep in c.getUsedConstantsAsSet do pending := pending.push dep
  logInfo m!"Checked owners and {count} declarations. Axioms {allowed.filter seen.contains}"
