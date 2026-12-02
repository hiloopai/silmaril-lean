module

import Silmaril.Logic.ACL2.X86Run.WithStep.CompatibilityBounds.Thms
import Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Thms
import Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize.Thms
import Silmaril.Logic.ACL2.X86Run.WithStep.OperationMode.Thms
import Lean

open Silmaril.Logic.ACL2.X86Run.WithStep
open Silmaril.Logic.ACL2.X86Run.WithStep.CompatibilityBounds

example : Source.boundsCases.all (fun (mode, segment, state, expected) =>
    decide (bounds mode segment state = expected)) = true := by decide +kernel

example : Source.continuationCases.all (fun (address, segment, size, state, expected) =>
    decide (continueAtCompatibility address segment size state = expected)) = true := by decide +kernel

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[``addressWithFinalizer_equation, ``bounds_equation, ``continue_equation, ``segmentBase_equation, ``segmentBaseA_equation,
    ``descriptorDB_equation, ``descriptorE_equation, ``descriptorFix_equation, ``AddIp.segmentLimit_equation,
    ``AddressSize.segmentAttribute_equation, ``AddressSize.descriptorD_equation, ``OperationMode.msr_equation]
  for declaration in declarations do
    for axiomName in ← Lean.collectAxioms declaration do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
  Lean.logInfo m!"ACL2 compatibility bounds: audited {declarations.size} declarations"
