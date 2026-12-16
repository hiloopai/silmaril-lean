module

import all Silmaril.SSA.Refinement.GradedRunValidity.Examples
import all Silmaril.SSA.Refinement.GradedRunValidity.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check transitive axiom dependencies, including generated declarations. -/

open Lean

run_cmd do
  let env := (← getEnv).setExporting false
  let topic := `Silmaril.SSA.Refinement.GradedRunValidity
  forEachModuleInDir (topic.toString.replace "." "/") fun suffix => do
    unless (env.getModuleIdx? (topic ++ suffix)).isSome do
      throwError "Missing module {topic ++ suffix}"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut used : NameSet := {}
  let mut count : Nat := 0
  for m in env.header.modules, data in env.header.moduleData do
    unless topic.isPrefixOf m.module do continue
    unless m.importAll && m.hasData do throwError "Missing bodies for {m.module}"
    for c in data.constants do
      count := count + 1
      for ax in (← collectAxioms c.name) do
        unless allowed.contains ax do throwError "{c.name} depends on {ax}"
        used := used.insert ax
  if count == 0 then throwError "No graded run contracts audited"
  logInfo m!"Audited {count} entries. Axioms used: {used.toList}"
