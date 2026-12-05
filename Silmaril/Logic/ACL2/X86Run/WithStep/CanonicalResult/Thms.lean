module

public import Silmaril.Logic.ACL2.X86Run.WithStep.CanonicalResult.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Thms
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CanonicalResult

open Standard Object

/-- The native canonical predicate is the body already checked in ADD-TO-*IP. -/
theorem canonical_equation (address : Object) :
    AddIp.canonical address = AddIp.eval Source.canonicalFormals Source.canonical
      (by decide) (fun _ => address) :=
  AddIp.canonical_equation address

theorem finish_equation (address : Object) : finish address = evalFinish address := rfl

theorem success_iff (address : Object) : (finish address).car = nil ↔
    ∃ n : Int, address = integer n ∧ -(2 ^ 47) ≤ n ∧ n < 2 ^ 47 := by
  rw [← AddIp.canonical_eq_truth_iff]
  cases h : Status.Environment.signedByteP 48 address <;>
    simp [finish, AddIp.canonical, h, ofBool, ofList, car]
  simp [nil]

end Silmaril.Logic.ACL2.X86Run.WithStep.CanonicalResult
