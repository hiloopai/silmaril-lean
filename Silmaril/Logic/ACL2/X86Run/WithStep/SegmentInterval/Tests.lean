module

import Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval.Thms
import Lean

open Silmaril.Logic.ACL2 X86Run.WithStep.SegmentInterval

example : Source.observations.all (fun (bounds, address, segment, size, expected) =>
    decide (finish bounds address segment size = expected)) = true := by decide +kernel

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[``finish_equation, ``finish_of_contains, ``narrow_equation]
  for declaration in declarations do
    for axiomName in ← Lean.collectAxioms declaration do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
  Lean.logInfo m!"ACL2 compatibility interval: audited {declarations.size} declarations"
