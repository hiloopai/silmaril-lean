module

public import Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.ReadIp.Thms
import Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.AddIp

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.AddIp

open Standard Object Status

theorem segmentLimit_equation (index state : Object) :
    segmentLimit index state = eval Source.segmentLimitFormals Source.segmentLimit
      (by decide) ![index, state] := rfl

theorem segmentLimitA_equation (index state : Object) :
    segmentLimit index state = eval Source.segmentLimitAFormals Source.segmentLimitA
      (by decide) ![index, state] := rfl

theorem segmentLimit_of_rejected (index state : Object) (h : recordP AppView.primitives state = false) :
    segmentLimit index state = integer 0 :=
  AppView.persistentRead_of_not_recordP segmentLimitKey index state h

theorem integerRange_equation (lower upper value : Object) :
    integerRange lower upper value = eval Source.integerRangeFormals Source.integerRange
      (by decide) ![lower, upper, value] := rfl

theorem integerRange_integerBounds (lower upper : Int) (value : Object) :
    integerRange (integer lower) (integer upper) value =
      ofBool (value.integerValue?.any fun n => decide (lower ≤ n ∧ n < upper)) :=
  Proofs.Logic.ACL2.X86Run.WithStep.AddIp.integerRange_integerBounds lower upper value

theorem zip_equation (value : Object) :
    zip value = eval Source.zipFormals Source.zip (by decide) (fun _ => value) := rfl

theorem fix_equation (value : Object) :
    value.fix = eval Source.fixFormals Source.fix (by decide) (fun _ => value) :=
  Proofs.Logic.ACL2.X86Run.WithStep.AddIp.fix_equation value

theorem exptAtTwo_equation (n : Nat) :
    exptAtTwo (integer 2) (integer n) =
      eval Source.exptFormals Source.expt (by decide) ![integer 2, integer n] :=
  Proofs.Logic.ACL2.X86Run.WithStep.AddIp.exptAtTwo_equation n

theorem signedByte48_equation (value : Object) :
    canonical value = eval Source.signedByteFormals Source.signedByte
      (by decide) ![integer 48, value] :=
  Proofs.Logic.ACL2.X86Run.WithStep.AddIp.signedByte48_equation value

theorem canonical_equation (value : Object) :
    canonical value = eval Source.canonicalFormals Source.canonical (by decide) (fun _ => value) := rfl

theorem canonical_eq_truth_iff (value : Object) :
    canonical value = truth ↔ ∃ n : Int, value = integer n ∧ -(2 ^ 47) ≤ n ∧ n < 2 ^ 47 :=
  Proofs.Logic.ACL2.X86Run.WithStep.AddIp.canonical_eq_truth_iff value

theorem add_equation (mode ip delta state : Object) :
    add mode ip delta state =
      eval Source.addFormals Source.add (by decide) ![mode, ip, delta, state] := rfl

theorem add_result_list (mode ip delta state : Object) :
    ∃ flag value, add mode ip delta state = ofList [flag, value] :=
  Proofs.Logic.ACL2.X86Run.WithStep.AddIp.add_result_list mode ip delta state

end Silmaril.Logic.ACL2.X86Run.WithStep.AddIp
