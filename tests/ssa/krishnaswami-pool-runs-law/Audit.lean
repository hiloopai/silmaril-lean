module

import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Thms
meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Check ownership of Neel Krishnaswami’s two revisions, including the precise dependencies
of the discard fields. Run ClosureAudit separately for the transitive axiom check. -/

open Lean

run_cmd do
  let api := `Silmaril.SSA.KrishnaswamiPoolRunsLaw
  let proofs := `Silmaril.Proofs.SSA.KrishnaswamiPoolRunsLaw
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
  let defs := [`SSA.SC.PoolEqAtRuns, `SSA.SC.AgreeAtAll, `SSA.Ref.PoolEqTRuns,
    `SSA.Ref.PoolThreadLawsRuns, `SSA.Ref.PoolForkLawsRuns, `SSA.Ref.PoolRoLawsOrder,
    `SSA.Ref.PoolInnerLawsRuns, `SSA.Ref.PoolRoLawsTrees, `SSA.Ref.RoEndsTot]
  let rules := [`SSA.SC.AgreeAtAll.agreeAt, `SSA.SC.AgreeAtAll.poolEqAtRuns,
    `SSA.Ref.poolEqAtRuns_of, `SSA.Ref.ceqRegRuns_pool_iff, `SSA.Ref.satOrder_pool_iff,
    `SSA.Ref.poolLawRuns_newlockDestroy, `SSA.Ref.poolLawRuns_acquireRelease,
    `SSA.Ref.poolLawRuns_joinJoin, `SSA.Ref.poolLawRuns_detachJoin, `SSA.Ref.poolLawRuns_detachDetach,
    `SSA.Ref.poolLawRuns_detachNewlock, `SSA.Ref.poolLawRuns_detachAcquire,
    `SSA.Ref.poolLawRuns_detachRelease, `SSA.Ref.poolLawRuns_detachDestroy,
    `SSA.Ref.poolLawRuns_detachFork, `SSA.Ref.poolLawRuns_forkFork, `SSA.Ref.poolThreadLawsRuns,
    `SSA.Ref.agreeAtAll_observe, `SSA.Ref.poolEqAtRuns_observe, `SSA.Ref.poolInnerLawsRuns,
    `SSA.Ref.poolRoLawsOrder, `SSA.Ref.poolEqAtRuns_ofLaws, `SSA.Ref.satOrder_ofPool]
  let std := [`SSA.SC.Std.satOrder_std, `SSA.SC.Std.satOrder_std_ofTrees]
  let changed := [(`SSA.Ref.PoolRoLawsTrees, `Historical.Discard.Defs),
    (`SSA.Ref.poolRoLawsOrder, `Historical.Discard.Thms),
    (`SSA.SC.Std.satOrder_std_ofTrees, `Historical.Standard.Thms)]
  let mut seen : NameHashSet := {}
  for (mod, ns) in [(`Conc.EqPoolRunsLaw.Defs, defs), (`Conc.EqPoolRunsLaw.Thms, rules),
      (`Std.SoundRunsOrder.Thms, std)] do
    for n in ns do
      if seen.contains n then throwError "Repeated name {n}"
      seen := seen.insert n
      checkOwner n (api ++ mod)
      checkAlias (n.replacePrefix `SSA `SSA.Designated) n
      if n == `SSA.Ref.RoEndsTot then continue
      let old := n.replacePrefix `SSA `SSA.V3e4adae
      if let some (_, owner) := changed.find? (·.1 == n) then
        checkOwner old (api ++ owner)
      else
        checkAlias old n
  unless seen.size == 34 do throwError "Incomplete inventory"
  for n in [`poolEqRuns, `CDerOn.soundOrder_std, `CDerOn.reg_order_std, `CEq.sound_std_order] do
    let canonical := `SSA.Designated.SC.Std ++ n
    let header := if n == `poolEqRuns then `Defs else `Thms
    checkOwner canonical (`Silmaril.SSA.KrishnaswamiSoundRuns.Std.SoundRunsOrder ++ header)
    checkAlias (`SSA.V3e4adae.SC.Std ++ n) canonical
  for (name, target) in [(`SSA.Ref.PoolRoLawsTrees.discard, `SSA.Pool.LeRet),
      (`SSA.V3e4adae.Ref.PoolRoLawsTrees.discard, `SSA.Pool.RoR),
      (`SSA.V3e4adae.Ref.PoolRoLawsTrees.discard, `SSA.Machine.Diverges),
      (`SSA.Ref.poolRoLawsOrder, `SSA.Ref.RoEndsTot),
      (`SSA.SC.Std.satOrder_std_ofTrees, `SSA.Ref.RoEndsTot),
      (`SSA.Ref.poolEqAtRuns_ofLaws, `SSA.RunOrder.Ref.CLaw)] do
    let some c := env.find? name | throwError "Missing declaration {name}"
    unless c.getUsedConstantsAsSet.contains target do throwError "{name} does not use {target}"
  -- No import, even a private proof import, may take a current header into the historical API.
  let historical := fun n => (api ++ `Historical).isPrefixOf n || (proofs ++ `Historical).isPrefixOf n
  for m in env.header.modules, data in env.header.moduleData do
    if historical m.module || m.module == api ++ `Thms then continue
    for dep in data.imports do
      if historical dep.module then throwError "{m.module} imports {dep.module}"
  logInfo "Checked both inventories, the discard premises and historical isolation."
