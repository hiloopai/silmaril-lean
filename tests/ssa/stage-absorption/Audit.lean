module

meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Check ownership and transitive dependencies at private import depth.
As in the StagePrefix audit, include opaque bodies and recursor rules. -/

open Lean

run_cmd do
  let api := `Silmaril.SSA.StageAbsorption
  let proofs := `Silmaril.Proofs.SSA.StageAbsorption
  let tests := `tests.ssa.«stage-absorption»
  let env ← importModules #[{ module := tests ++ `Replay }] {} (level := .private)
  let topics := [api, proofs, tests]
  for topic in topics do
    forEachModuleInDir (topic.toString false |>.replace "." "/") fun suffix => do
      if topic == tests && suffix == `Audit then return
      unless (env.getModuleIdx? (topic ++ suffix)).isSome do
        throwError "Missing module {topic ++ suffix}"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut owners : NameMap Name := {}
  let mut used : NameHashSet := {}
  let mut count : Nat := 0
  for m in env.header.modules, data in env.header.moduleData do
    unless topics.any (·.isPrefixOf m.module) do continue
    unless data.isModule && m.importAll && m.hasData do throwError "Missing bodies for {m.module}"
    if api.isPrefixOf m.module then
      for dep in data.imports do
        if dep.isExported && (`Silmaril.Proofs).isPrefixOf dep.module then
          throwError "{m.module} exposes {dep.module}"
    for decl in data.constants do
      count := count + 1
      if owners.contains decl.name then throwError "Duplicate declaration {decl.name}"
      owners := owners.insert decl.name m.module
      let mut todo := #[decl.name]
      while let some n := todo.back? do
        todo := todo.pop
        if used.contains n then continue
        used := used.insert n
        let some c := env.find? n | throwError "Missing dependency {n}"
        if c.isUnsafe || (c.isAxiom && !allowed.contains n) then
          throwError "{decl.name} depends on {n}"
        for key in c.getUsedConstantsAsSet do
          todo := todo.push key
        match c with
        | .inductInfo i => todo := todo ++ i.all.toArray
        | .recInfo r =>
          for rule in r.rules do
            todo := (todo.push rule.ctor) ++ rule.rhs.getUsedConstants
        | _ => pure ()
  if count == 0 then throwError "No stage declarations"
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if let some owner := owners.find? c.name then
        unless owner == m.module do throwError "{c.name} also declared by {m.module}"
  logInfo m!"{count} entries, {used.size} dependencies including roots. Axioms {allowed.filter used.contains}."
