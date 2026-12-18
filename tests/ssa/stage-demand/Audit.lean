module

meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Check the StageDemand proof and test closure, following the StageBatch audit. -/

open Lean

run_cmd do
  let api := `Silmaril.SSA.StageDemand
  let tests := `tests.ssa.«stage-demand»
  let topics := [api, `Silmaril.Proofs.SSA.StageDemand, tests]
  let env ← importModules #[{module := tests ++ `Client}] {} (level := .private)
  for topic in topics do
    forEachModuleInDir (topic.toString false |>.replace "." "/") fun suffix => do
      if topic == tests && suffix == `Audit then return
      unless (env.getModuleIdx? (topic ++ suffix)).isSome do
        throwError "Missing module {topic ++ suffix}"
  let mut roots : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless topics.any (·.isPrefixOf m.module) do continue
    unless data.isModule && m.importAll && m.hasData do throwError "Missing bodies for {m.module}"
    if api.isPrefixOf m.module then
      for dep in data.imports do
        if dep.isExported && (`Silmaril.Proofs).isPrefixOf dep.module then
          throwError "Exposed implementation {dep.module}"
    for c in data.constants do roots := roots.insert c.name
  unless roots.contains `SSA.Pool.StageDemand.Example.not_progress_of_equiv do
    throwError "Missing refutation"
  let mut seen : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      unless roots.contains c.name do continue
      if seen.contains c.name || env.getModuleIdxFor? c.name != env.getModuleIdx? m.module then
        throwError "Owner mismatch for {c.name} in {m.module}"
      seen := seen.insert c.name
  let mut todo := roots.toList.toArray
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut used : NameHashSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if used.contains n then continue
    used := used.insert n
    let some c := env.find? n | throwError "Missing {n}"
    if c.isUnsafe || c.isPartial || (c.isAxiom && !allowed.contains n) then
      throwError "Unexpected dependency {n}"
    todo := todo ++ c.type.getUsedConstants
    if let some body := c.value? (allowOpaque := true) then
      todo := todo ++ body.getUsedConstants
    match c with
    | .inductInfo i => todo := todo ++ i.all.toArray ++ i.ctors.toArray
    | .ctorInfo i => todo := todo.push i.induct
    | .recInfo r =>
      todo := todo ++ r.all.toArray
      for rule in r.rules do todo := (todo.push rule.ctor) ++ rule.rhs.getUsedConstants
    | _ => pure ()
  logInfo m!"{roots.size} unique roots, {used.size} declarations, axioms {allowed.filter used.contains}"
