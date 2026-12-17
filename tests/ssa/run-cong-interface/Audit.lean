module

import Silmaril.SSA.RunCong.Interface.Thms
meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Check ownership of the §4.15 interface and audit all of its proof
dependencies, including opaque bodies hidden by ordinary imports. -/

open Lean

run_cmd do
  let api := `Silmaril.SSA.RunCong.Interface
  let proofs := `Silmaril.Proofs.SSA.RunCong.Interface
  let pool := `Silmaril.SSA.KrishnaswamiLoopRuns.Conc.EqPoolRuns
  let env ← importModules #[{module := api ++ `Thms}] {} (level := .private)
  for topic in [api, proofs, pool] do
    forEachModuleInDir (topic.toString.replace "." "/") fun suffix => do
      unless (env.getModuleIdx? (topic ++ suffix)).isSome do
        throwError "Missing module {topic ++ suffix}"
  -- Account for every named source declaration, including both loop spellings.
  let checkOwner := fun (name owner : Name) => do
    let some idx := env.getModuleIdxFor? name | throwError "Missing declaration {name}"
    unless some idx == env.getModuleIdx? owner do throwError "{owner} does not own {name}"
  let checkAlias := fun (spelling target : Name) => do
    let actual ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent spelling)
    unless actual == target do throwError "{spelling} resolves to {actual}, expected {target}"
  for suffix in [`ValidRuns.rounds, `LeRet.rounds_runs, `LeRet.dagger_cutOff_runs,
      `showsFin_dagger_runs, `ShowsStuckS.dagger_runs, `LeRet.dagger_runs_of] do
    checkOwner (`SSA.Pool ++ suffix) (api ++ `PoolLeRLoopRuns.Thms)
    checkAlias (`SSA.SC.Pool ++ suffix) (`SSA.Pool ++ suffix)
  for (name, owner) in [
      (`SSA.Designated.SC.EqSem, `Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSem.Defs),
      (`SSA.Designated.SC.PoolRelR, `Silmaril.SSA.KrishnaswamiOpSpecs.Conc.EqPoolR.Defs),
      (`SSA.SC.EqSemRuns, api ++ `EqSemRuns.Defs),
      (`SSA.SC.EqSemRuns.safe', api ++ `EqSemRuns.Thms),
      (`SSA.SC.PoolRelRuns, api ++ `EqPoolRuns.Defs),
      (`SSA.Ref.PoolDaggerInf, api ++ `EqPoolRuns.Defs),
      (`SSA.Ref.validRuns_any, api ++ `EqPoolRuns.Thms),
      (`SSA.SC.PoolRel.poolRelRuns, api ++ `EqPoolRuns.Thms),
      (`SSA.SC.EqSemRuns.ofPool, api ++ `EqPoolRuns.Thms),
      (`SSA.Ref.poolDaggerInf, pool ++ `Thms),
      (`SSA.SC.EqSemRuns.pool, pool ++ `Thms),
      (`SSA.Designated.SC.RunCong.iter, api ++ `Thms),
      (`SSA.Designated.SC.EqSemRuns.poolOf, api ++ `Thms)] do
    checkOwner name owner
  for field in [`safe, `refl, `symm, `trans, `bind, `dagger, `fork, `frame, `forget] do
    checkOwner (`SSA.SC.PoolRelRuns ++ field) (api ++ `EqPoolRuns.Thms)
  for suffix in [`EqSemRuns, `EqSemRuns.ofPool, `PoolRelRuns, `PoolRelRuns.symm] do
    checkAlias (`SSA.Designated.SC ++ suffix) (`SSA.SC ++ suffix)
  checkAlias `SSA.Designated.SC.EqSemRuns.pool `SSA.SC.EqSemRuns.pool
  checkAlias `SSA.SC.poolDaggerInf `SSA.Ref.poolDaggerInf
  checkAlias `SSA.Designated.SC.poolDaggerInf `SSA.Ref.poolDaggerInf
  checkAlias `SSA.SC.PoolDaggerInf `SSA.Ref.PoolDaggerInf
  checkAlias `SSA.Designated.SC.PoolDaggerInf `SSA.Ref.PoolDaggerInf
  checkAlias `SSA.Designated.SC.PoolRelR.poolRelRuns `SSA.SC.PoolRel.poolRelRuns
  for suffix in [`Reg, `Lab, `Reg.le, `Lab.le, `Reg.partial_iff, `Lab.partial_iff] do
    checkAlias (`SSA.SC.PoolRelRuns ++ suffix) (`SSA.Designated.SC.PoolRelRuns ++ suffix)
  for kind in [`Reg, `Lab] do
    let source := `SSA.SC.EqSemRuns ++ kind
    let target := `SSA.Designated.SC.EqSemRuns ++ kind
    checkOwner target (api ++ `Defs)
    checkAlias source target
    for rule in [`symm, `trans, `valid, `refl_iff] do
      checkOwner (target ++ rule) (api ++ `Thms)
      checkAlias (source ++ rule) (target ++ rule)
  -- Iter may itself import the finite rules. Keep this dependency one-way.
  let leaf ← importModules #[{module := api ++ `PoolLeRLoopRuns.Thms}] {} (level := .private)
  for name in leaf.header.moduleNames do
    if (`Silmaril.SSA.RunCong.Iter).isPrefixOf name || name == api ++ `Thms then
      throwError "Loop header depends on {name}"
  let mut pending := #[]
  for m in env.header.modules, data in env.header.moduleData do
    unless [api, proofs, pool].any (·.isPrefixOf m.module) do continue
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
