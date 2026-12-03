module

import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk.Thms
import Silmaril.Logic.ACL2.X86Run.Status.AppView.Thms
import Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalRead.Thms
import Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Thms
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Data.Nat.Bits

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk

open Standard Object Status

example : Source.observations.all (fun (state, result) =>
    decide (markingView state = result)) = true := by decide +kernel

private def systemState : Object := .ofList [.ofList [.cons (.cons appViewKey nil) nil]]

private def control : Pml4EntryFields.Control := ![integer 11, integer 12, integer 13, integer 14,
  integer 15, integer 16, integer 17, integer 18]

private def observe : Calls :=
  ⟨fun _ _ => integer 16, fun _ => integer 0, fun _ => integer 1, fun entry => entry,
    fun args => .ofList [nil, args 1, args 14],
    fun args => .ofList [nil, args 6, args 13]⟩

example : walk observe (integer 7) (integer 9) nil control = .ofList [truth, integer 0, nil] := by
  decide +kernel

example : walk observe (integer 7) (integer 9) systemState control =
    .ofList [nil, integer 12, systemState] := by decide +kernel

example : walk { observe with permission := fun args => .ofList [integer 0, args 1, args 14] }
    (integer 7) (integer 9) systemState control =
      .ofList [Pml4Returns.pageFault, integer 7, systemState] := by decide +kernel

example : prelude (logicalCalls observe.permission observe.pdpt) (fun args => args 1)
    (integer (2 ^ 39 + 7)) (integer 4105) systemState = integer 4104 := by decide +kernel

#print axioms markingView_equation
#print axioms markingViewA_equation
#print axioms readMarking_equation
#print axioms markingView_of_not_recordP
#print axioms walk_equation
#print axioms logicalWalk_equation
#print axioms AppView.xr_equation
#print axioms PhysicalRead.read64_equation
#print axioms PeripheralWrite.write64_equation

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk
