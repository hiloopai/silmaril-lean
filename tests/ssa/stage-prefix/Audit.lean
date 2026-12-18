module

meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Check the independent StagePrefix additions at private depth, following
the StageLink audit. Traverse opaque values and recursor rules as well. -/

open Lean

run_cmd do
  let api := `Silmaril.SSA.StagePrefix
  let tests := `tests.ssa.«stage-prefix»
  let topics := [api, `Silmaril.Proofs.SSA.StagePrefix, tests]
  let env ← importModules #[{ module := tests ++ `Replay }] {} (level := .private)
  for topic in topics do
    forEachModuleInDir (topic.toString false |>.replace "." "/") fun suffix => do
      if topic == tests && suffix == `Audit then return
      unless (env.getModuleIdx? (topic ++ suffix)).isSome do
        throwError "Missing module {topic ++ suffix}"
  let mut owners : NameMap Name := {}
  let mut todo := #[]
  for m in env.header.modules, data in env.header.moduleData do
    unless topics.any (·.isPrefixOf m.module) do continue
    unless data.isModule && m.importAll && m.hasData do throwError "Missing bodies for {m.module}"
    if api.isPrefixOf m.module then
      for dep in data.imports do
        if dep.isExported && (`Silmaril.Proofs).isPrefixOf dep.module then
          throwError "{m.module} exposes {dep.module}"
    for c in data.constants do
      if owners.contains c.name then throwError "Repeated {c.name}"
      owners := owners.insert c.name m.module
      todo := todo.push c.name
  let count := todo.size
  if count == 0 then throwError "No declarations"
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if let some owner := owners.find? c.name then
        unless owner == m.module do throwError "{c.name} also declared by {m.module}"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut used : NameHashSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if used.contains n then continue
    used := used.insert n
    let some c := env.find? n | throwError "Missing {n}"
    if c.isUnsafe || (c.isAxiom && !allowed.contains n) then throwError "Unexpected dependency {n}"
    match c with
    | .inductInfo i => todo := todo ++ i.all.toArray ++ i.ctors.toArray
    | .recInfo r =>
      for rule in r.rules do
        todo := (todo.push rule.ctor) ++ rule.rhs.getUsedConstants
    | _ => pure ()
    todo := todo ++ c.type.getUsedConstants
    if let some body := c.value? (allowOpaque := true) then
      todo := todo ++ body.getUsedConstants
  logInfo m!"{count} declarations, {used.size} dependencies including roots. Axioms {allowed.filter used.contains}."
