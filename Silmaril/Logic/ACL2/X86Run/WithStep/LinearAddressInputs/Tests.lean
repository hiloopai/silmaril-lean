module

import Silmaril.Logic.ACL2.X86Run.WithStep.LinearAddressInputs.Thms
import Silmaril.Logic.ACL2.X86Run.Status.Rip.Thms
import Lean

open Silmaril.Logic.ACL2.Standard Object
open Silmaril.Logic.ACL2.X86Run.Status
open Silmaril.Logic.ACL2.X86Run.WithStep.LinearAddressInputs

example : Source.observations.all (fun (address, access, state, expected) =>
    let observe := fun normalized kind original => ofList [normalized, kind, original]
    decide (translateWith observe address access state = expected)) = true := by decide +kernel

example : Source.memberCases.all (fun (value, values, expected) =>
    decide (memberEqual value values = expected)) = true := by decide +kernel

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[``member_equation, ``translateWith_equation, ``applicationView_error, ``systemView_inputs,
    ``Rip.logext_equation, ``AppView.appView_equation, ``AppView.endp_equation]
  for declaration in declarations do
    for axiomName in ← Lean.collectAxioms declaration do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
  Lean.logInfo m!"ACL2 linear address inputs: audited {declarations.size} declarations"
