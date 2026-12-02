module

import Silmaril.Logic.ACL2.X86Run.WithStep.AppByteRead.Thms
import Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Thms
import Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Thms
import Silmaril.Logic.ACL2.X86Run.Status.AppView.Thms
import Silmaril.Logic.ACL2.Standard.IntegerBits.Thms
import Lean

open Silmaril.Logic.ACL2.Standard
open Silmaril.Logic.ACL2.X86Run.Status
open Silmaril.Logic.ACL2.X86Run.WithStep
open Silmaril.Logic.ACL2.X86Run.WithStep.AppByteRead

example : Source.observations.all (fun (address, _, state, system, virtual, single, rb) =>
    decide (rvm address state = virtual ∧ one address state = single ∧
      selectView address state system = rb)) = true := by decide +kernel

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[``n48_equation, ``rvm_equation, ``zero_equation, ``one_equation,
    ``selectView_equation, ``rb_application_view, ``PeripheralClock.readByte_equation,
    ``PeripheralClock.readByteA_equation, ``AddIp.canonical_equation, ``AddIp.signedByte48_equation,
    ``Object.binaryLogior_eq, ``Object.ash_eq, ``AppView.appView_equation]
  for declaration in declarations do
    for axiomName in ← Lean.collectAxioms declaration do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
  Lean.logInfo m!"ACL2 RB application-view byte: audited {declarations.size} declarations"
