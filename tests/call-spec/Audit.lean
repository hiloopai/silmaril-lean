module

meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Audit both public closures, including private proofs and generated declarations. -/

open Lean

run_cmd do
  let roots := #[`Silmaril.Numeric.JulianDate.Thms, `Silmaril.SSA.CallSpec.Thms]
  let env ← importModules (roots.map fun root => { module := root }) {} (level := .private)
  let topics := [`Silmaril.Semantics.CallSpec, `Silmaril.Logic.Hoare.CallSpec,
    `Silmaril.SSA.CallSpec, `Silmaril.Numeric.JulianDate,
    `Silmaril.Proofs.Semantics.CallSpec, `Silmaril.Proofs.Numeric.JulianDate]
  for topic in topics do
    forEachModuleInDir (topic.toString.replace "." "/") fun suffix => do
      unless (env.getModuleIdx? (topic ++ suffix)).isSome do
        throwError "Missing module {topic ++ suffix}"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  let mut count : Nat := 0
  for m in env.header.modules, data in env.header.moduleData do
    unless topics.any (·.isPrefixOf m.module) do continue
    unless m.importAll && m.hasData do throwError "Missing bodies for {m.module}"
    for root in data.constants do
      count := count + 1
      let mut todo := #[root.name]
      while let some name := todo.back? do
        todo := todo.pop
        if seen.contains name then continue
        seen := seen.insert name
        let some decl := env.find? name | throwError "Missing declaration {name}"
        if decl.isAxiom && !allowed.contains name then
          throwError "{root.name} depends on {name}"
        for dep in decl.getUsedConstantsAsSet do todo := todo.push dep
  if count == 0 then throwError "Empty audit"
  logInfo m!"Audited {count} entries. Axioms used: {allowed.filter seen.contains}"
