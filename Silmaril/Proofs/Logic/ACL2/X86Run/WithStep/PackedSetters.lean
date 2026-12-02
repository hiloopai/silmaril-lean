module

public import Silmaril.Logic.ACL2.X86Run.WithStep.PackedSetters.Check
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.PackedSetters

open Silmaril.Logic.ACL2.Standard Object
open Silmaril.Logic.ACL2.X86Run.WithStep.PackedSetters

theorem ifix_equation (x : Object) :
    x.ifix = eval Source.ifixFormals Source.ifix (by decide) (fun _ => x) := by
  change x.ifix = if ofBool x.integerp = nil then integer 0 else x
  cases h : x.integerValue? with
  | none => simp [Object.ifix, Object.integerp, ofBool, h]
  | some n => rw [(integerValue?_eq_some_iff x n).mp h]; rfl

theorem nfix_equation (x : Object) :
    x.nfix = eval Source.nfixFormals Source.nfix (by decide) (fun _ => x) := by
  change x.nfix =
    if (if ofBool x.integerp = nil then nil else (x.less (integer 0)).logicalNot) = nil then
      integer 0
    else x
  cases h : x.integerValue? with
  | none => simp [Object.nfix, natRank, Object.integerp, ofBool, h]
  | some n =>
    rw [(integerValue?_eq_some_iff x n).mp h]
    have lt : (integer n).less (integer 0) = ofBool (decide (n < 0)) := by
      have cast : (n : Rat) < 0 ↔ n < 0 := by
        simpa only [Rat.intCast_zero] using (Rat.intCast_lt_intCast (a := n) (b := 0))
      simp [Object.less, integer, real, imag, cast]
    change integer n.toNat =
      if (if truth = nil then nil else ((integer n).less (integer 0)).logicalNot) = nil then
        integer 0
      else integer n
    by_cases neg : n < 0
    · simp [lt, neg, ofBool, logicalNot, Object.equal, Int.toNat_of_nonpos (Int.le_of_lt neg)]
    · simp [lt, neg, ofBool, logicalNot, Object.equal, Int.toNat_of_nonneg (Int.le_of_not_gt neg)]

end Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.PackedSetters
