module

import Silmaril.Logic.ACL2.X86Run.WithStep.CanonicalResult.Thms
import Lean

open Silmaril.Logic.ACL2.X86Run.WithStep.CanonicalResult

example : Source.observations.all (fun (address, expected) =>
    decide (finish address = expected)) = true := by decide +kernel

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[``finish_equation, ``canonical_equation, ``success_iff]
  for declaration in declarations do
    for axiomName in ← Lean.collectAxioms declaration do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
  Lean.logInfo m!"ACL2 canonical result: audited {declarations.size} declarations"
