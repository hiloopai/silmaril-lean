module

import Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalByteRead.Thms
import Silmaril.Logic.ACL2.X86Run.Status.AppView.Thms
import Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Thms
import Silmaril.Logic.ACL2.Standard.IntegerBits.Thms
import Lean

open Silmaril.Logic.ACL2.Standard Object
open Silmaril.Logic.ACL2.X86Run.Status
open Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalByteRead

example : Source.observations.all (fun (addresses, state, expected) =>
    let value := if addresses.consp then singletonValue addresses.car state else integer 0
    decide (addresses.cdr.consp = false ∧ value = expected)) = true := by decide +kernel

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[``atom_equation, ``cons_equation, ``cons_atom_equation, ``singleton_equation,
    ``PeripheralClock.readByte_equation, ``PeripheralClock.readByteA_equation, ``AppView.endp_equation,
    ``Object.binaryLogior_eq, ``Object.ash_eq]
  for declaration in declarations do
    for axiomName in ← Lean.collectAxioms declaration do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
  Lean.logInfo m!"ACL2 physical-memory singleton: audited {declarations.size} declarations"
