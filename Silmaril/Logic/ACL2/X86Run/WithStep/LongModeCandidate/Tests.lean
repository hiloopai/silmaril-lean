module

import Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate.Thms
import Silmaril.Logic.ACL2.X86Run.WithStep.OperationMode.Thms
import Silmaril.Logic.ACL2.X86Run.Status.Rip.Thms
import Lean

open Silmaril.Logic.ACL2.X86Run.WithStep
open Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate

example : Source.candidateCases.all (fun (effective, segment, bounds, expected) =>
    decide (candidateFromBounds effective segment bounds = expected)) = true := by decide +kernel

example : Source.boundsCases.all (fun (segment, state, expected) =>
    decide (boundsAt64 segment state = expected)) = true := by decide +kernel

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[``candidate_equation, ``candidateFromBounds_equation, ``boundsAt64_equation,
    ``unsigned64_equation, ``signed64_equation, ``hide_equation, ``OperationMode.msr_equation,
    ``Silmaril.Logic.ACL2.X86Run.Status.Rip.logext_equation]
  for declaration in declarations do
    for axiomName in ← Lean.collectAxioms declaration do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
  Lean.logInfo m!"ACL2 long-mode candidate: audited {declarations.size} declarations"
