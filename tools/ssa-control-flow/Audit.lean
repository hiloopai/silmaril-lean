module

import Silmaril.SSA.ControlFlow.Examples.Thms
import Silmaril.Machine.Region.X86.ControlFlow.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check public declarations and their transitive dependencies,
including proof terms from private imports. -/

open Lean

run_cmd do
  let roots := [`Silmaril.SSA.ControlFlow, `Silmaril.Machine.Region.X86.ControlFlow]
  let env ← getEnv
  for root in roots do
    let mut count : Nat := 0
    for (name, _) in env.constants.toList do
      if root.isPrefixOf name then
        let axioms ← collectAxioms name
        for ax in axioms do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{name} depends on {ax}"
        count := count + 1
        logInfo m!"{name} {axioms}"
    if count = 0 then throwError "no declarations under {root}"
    logInfo m!"{root} checked {count} declarations"
