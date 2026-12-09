module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Sib.Check
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Sib

open Standard Object

theorem fixByte_equation (byte : Object) :
    fixByte byte = eval Source.fixByteFormals Source.fixByte (by decide) (fun _ => byte) := rfl

theorem modField_equation (byte : Object) :
    modField byte = eval Source.modFieldFormals Source.modField (by decide) (fun _ => byte) := rfl

theorem rmField_equation (byte : Object) :
    rmField byte = eval Source.rmFieldFormals Source.rmField (by decide) (fun _ => byte) := rfl

theorem predicate_equation (byte address16 : Object) :
    predicate byte address16 =
      eval Source.predicateFormals Source.predicate (by decide) ![byte, address16] := rfl

theorem predicate_eq_truth_iff (byte address16 : Object) :
    predicate byte address16 = truth ↔
      address16 = nil ∧ rmField byte = integer 4 ∧ modField byte ≠ integer 3 := by
  by_cases ha : address16 = nil <;> by_cases hr : rmField byte = integer 4 <;>
    by_cases hm : modField byte = integer 3 <;>
    simp [predicate, logicalNot, eql, Object.equal, ofBool, ha, hr, hm]

end Silmaril.Logic.ACL2.X86Run.WithStep.Sib
