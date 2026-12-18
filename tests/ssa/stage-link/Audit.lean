module

meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Check ownership and transitive dependencies at private import depth.
The traversal follows the repository's annotated-transport audit. -/

open Lean

run_cmd do
  let api := `Silmaril.SSA.StageLink
  let proofs := `Silmaril.Proofs.SSA.StageLink
  let tests := `tests.ssa.«stage-link»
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
      let mut todo := #[decl]
      while let some c := todo.back? do
        todo := todo.pop
        if c.isAxiom && !allowed.contains c.name then
          throwError "{decl.name} depends on {c.name}"
        for n in c.getUsedConstantsAsSet do
          if used.contains n then continue
          let some dep := env.find? n | throwError "Missing dependency {n}"
          used := used.insert n
          todo := todo.push dep
  if count == 0 then throwError "No stage declarations"
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if let some owner := owners.find? c.name then
        unless owner == m.module do throwError "{c.name} also declared by {m.module}"
  logInfo m!"Audited {count} entries. Transitive axioms: {allowed.filter used.contains}."
