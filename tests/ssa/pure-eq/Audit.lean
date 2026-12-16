module

meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! # Check the private proof closure of the pure equality client -/

open Lean

run_cmd do
  let env ← importModules #[{module := `Silmaril.SSA.PureEq.Tests}] {} (level := .private)
  let topics := [`Silmaril.SSA.PureEq, `Silmaril.Proofs.SSA.PureEq]
  for topic in topics do
    forEachModuleInDir (topic.toString.replace "." "/") fun name => do
      unless (env.getModuleIdx? (topic ++ name)).isSome do
        throwError "missing {topic ++ name}"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut pending := #[]
  for m in env.header.modules, data in env.header.moduleData do
    unless topics.any (·.isPrefixOf m.module) do continue
    unless m.hasData && m.importAll do throwError "missing private bodies in {m.module}"
    for decl in data.constants do
      pending := pending.push decl.name
  let count := pending.size
  if count == 0 then throwError "empty axiom audit"
  let mut seen : NameHashSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some decl := env.find? name | throwError "missing {name}"
    if decl.isAxiom && !allowed.contains name then throwError "forbidden axiom {name}"
    for dependency in decl.getUsedConstantsAsSet do
      pending := pending.push dependency
  logInfo m!"Audited {count} entries. Axioms used: {allowed.filter seen.contains}"
