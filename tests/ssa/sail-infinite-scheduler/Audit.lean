module

meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Check the whole imported SSA and Sail proof closure, following opaque bodies.
Adapted from `tests/ssa/sail-mixed-scheduler/Audit.lean`. -/

open Lean

run_cmd do
  let root := `Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Thms
  let env ← importModules #[{ module := root }] {} (level := .private)
  let topics := [`Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler, `Silmaril.Proofs.Machine.MemInterface.V2.Sail.InfiniteScheduler]
  for topic in topics do
    forEachModuleInDir (topic.toString.replace "." "/") fun suffix => do
      unless (env.getModuleIdx? (topic ++ suffix)).isSome do
        throwError "Missing {topic ++ suffix} from {root}"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  let mut total := 0
  let mut localCount := 0
  for m in env.header.modules, data in env.header.moduleData do
    unless (`Silmaril.SSA).isPrefixOf m.module || (`Silmaril.Proofs.SSA).isPrefixOf m.module ||
        (`Silmaril.Machine.MemInterface.V2.Sail).isPrefixOf m.module ||
        (`Silmaril.Proofs.Machine.MemInterface.V2.Sail).isPrefixOf m.module do
      continue
    unless m.importAll && m.hasData do throwError "Incomplete data for {m.module}"
    total := total + data.constants.size
    if topics.any (·.isPrefixOf m.module) then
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
  logInfo m!"Checked {localCount} InfiniteScheduler entries among {total} SSA and Sail entries. \
    Axioms used: {allowed.filter seen.contains}"
