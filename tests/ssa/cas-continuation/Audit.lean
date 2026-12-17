module

meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Check the transitive closure of the continuation and prefix topics, including opaque bodies.
Adapted from `tests/ssa/cas-choice/Audit.lean`. -/

open Lean

run_cmd do
  let roots := #[`Silmaril.SSA.CASContinuation.Thms, `Silmaril.SSA.CASChoice.Thms]
  let env ← importModules (roots.map fun name => { module := name }) {} (level := .private)
  let topics := [`Silmaril.SSA.CASContinuation, `Silmaril.Proofs.SSA.CASContinuation,
    `Silmaril.SSA.CASChoice, `Silmaril.Proofs.SSA.CASChoice,
    `Silmaril.SSA.CASWinners.Flip, `Silmaril.Proofs.SSA.CASWinners.Flip]
  for topic in topics do
    forEachModuleInDir (topic.toString.replace "." "/") fun suffix => do
      unless (env.getModuleIdx? (topic ++ suffix)).isSome do
        throwError "Missing {topic ++ suffix} from the public headers"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  let mut localCount : Nat := 0
  let mut moduleCount : Nat := 0
  for m in env.header.modules, data in env.header.moduleData do
    unless topics.any (·.isPrefixOf m.module) do continue
    unless m.importAll && m.hasData do throwError "Incomplete data for {m.module}"
    moduleCount := moduleCount + 1
    localCount := localCount + data.constants.size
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
  if localCount == 0 then throwError "Empty target"
  logInfo m!"Checked {localCount} continuation and prefix entries in {moduleCount} modules. \
    Axioms used: {allowed.filter seen.contains}"
