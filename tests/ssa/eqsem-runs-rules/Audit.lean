module

import Silmaril.SSA.RunCong.EqSemRunsRules.Thms
meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Check ownership of Neel Krishnaswami’s equality rules and audit all of its proof
dependencies, including opaque bodies hidden by ordinary imports. -/

open Lean

run_cmd do
  let api := `Silmaril.SSA.RunCong.EqSemRunsRules
  let proofs := `Silmaril.Proofs.SSA.RunCong.EqSemRunsRules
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
  let defs := [`SSA.SC.ValidAtRuns, `SSA.SC.RelAtRuns, `SSA.SC.CEqRegRuns, `SSA.SC.CEqLabRuns]
  let mut thms := [`SSA.Ref.validRegRuns_retVar, `SSA.Ref.validAtRuns_ret, `SSA.Ref.validRegRuns_retUnit]
  for n in [`post, `bindN] do
    thms := (`SSA.SC.EqSemRuns ++ n) :: thms
  for n in [`validAt, `symm, `trans, `post, `refl, `bind, `forget, `narrow, `frame] do
    thms := (`SSA.SC.RelAtRuns ++ n) :: thms
  for n in [`left, `symm, `right, `trans, `conseq, `narrow, `or, `bot, `app, `let_, `letpair,
      `case, `refl, `of_eq, `frame, `ex, `slet, `seqT, `seq, `seqU] do
    thms := (`SSA.SC.CEqRegRuns ++ n) :: thms
  for n in [`left, `symm, `right, `trans, `sub, `narrow, `fst, `snd, `pair, `lam, `refl, `of_eq,
      `frame, `slet, `fix, `fixUnique] do
    thms := (`SSA.SC.CEqLabRuns ++ n) :: thms
  unless defs.length == 4 && thms.length == 50 do throwError "Incomplete inventory"
  let bridges := [`SSA.SC.CEqRegRuns.iff_reg, `SSA.SC.CEqLabRuns.iff_lab]
  let mut names : NameHashSet := {}
  for n in defs ++ thms ++ bridges do
    if names.contains n then throwError "Repeated name {n}"
    names := names.insert n
    checkOwner n (api ++ (if defs.contains n then `Defs else `Thms))
    checkAlias (n.replacePrefix `SSA `SSA.Designated) n
  checkOwner `SSA.SC.EqSemRuns `Silmaril.SSA.RunCong.Interface.EqSemRuns.Defs
  for n in [`Reg, `Lab] do
    checkOwner (`SSA.Designated.SC.EqSemRuns ++ n) `Silmaril.SSA.RunCong.Interface.Defs
  -- Abstract laws do not depend on any concrete instance.
  if (env.getModuleIdx? `Silmaril.SSA.RunCong.Interface.EqPoolRuns.Thms).isSome then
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
