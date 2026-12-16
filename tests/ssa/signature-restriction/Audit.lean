module

meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Audit public statements and implementation bodies, including generated
declarations. Adapted from `tests/ssa/signature-transport/Audit.lean`. -/

open Lean

run_cmd do
  let api := `Silmaril.SSA.SignatureRestriction
  let proofs := `Silmaril.Proofs.SSA.SignatureRestriction
  let env ← importModules #[{ module := api ++ `Thms }] {} (level := .private)
  for topic in [api, proofs] do
    forEachModuleInDir (topic.toString.replace "." "/") fun suffix => do
      unless (env.getModuleIdx? (topic ++ suffix)).isSome do
        throwError "Missing {topic ++ suffix} from SignatureRestriction headers"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  let mut count := 0
  for m in env.header.modules, data in env.header.moduleData do
    unless api.isPrefixOf m.module || proofs.isPrefixOf m.module do continue
    unless data.isModule && m.importAll && m.hasData do
      throwError "Incomplete data for {m.module}"
    if api.isPrefixOf m.module then
      for dep in data.imports do
        if dep.isExported && (`Silmaril.Proofs).isPrefixOf dep.module then
          throwError "{m.module} exposes {dep.module}"
    count := count + data.constants.size
    for decl in data.constants do
      let mut todo := #[decl]
      while let some c := todo.back? do
        todo := todo.pop
        if c.isAxiom && !allowed.contains c.name then
          throwError "{decl.name} uses forbidden axiom {c.name}"
        for n in c.getUsedConstantsAsSet do
          if seen.contains n then continue
          let some dep := env.find? n | throwError "Missing dependency {n}"
          seen := seen.insert n
          todo := todo.push dep
  if count == 0 then throwError "No SignatureRestriction declarations"
  logInfo m!"Audited {count} declarations. Allowed axioms used {allowed.filter seen.contains}"
