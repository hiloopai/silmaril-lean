module

import Silmaril.Logic.ACL2.X86Run.WithStep.ReadPermission.Thms
import Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize.Thms
import Lean

open Silmaril.Logic.ACL2.X86Run.WithStep
open Silmaril.Logic.ACL2.X86Run.WithStep.ReadPermission

example : Source.observations.all (fun (mode, address, segment, access, state, continuation, test, result) =>
    decide (denied mode segment access state = test ∧
      guarded mode address segment access state continuation = result)) = true := by decide +kernel

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[``descriptorR_equation, ``descriptorFix_equation, ``numericNotEqual_equation,
    ``denied_equation, ``guarded_equation, ``AddressSize.segmentAttribute_equation,
    ``AddressSize.numericEqual_equation]
  for declaration in declarations do
    for axiomName in ← Lean.collectAxioms declaration do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
  Lean.logInfo m!"ACL2 RME08 permission: audited {declarations.size} declarations"
