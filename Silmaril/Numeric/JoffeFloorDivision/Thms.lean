module

public import Silmaril.Numeric.JoffeFloorDivision.Defs
import Init.Data.BitVec.Lemmas
import Init.Omega
import Silmaril.Proofs.Numeric.JoffeFloorDivision.Correctness

/-! # Correctness of the signed 86400 division profiles -/

public section

namespace Silmaril.Numeric.JoffeFloorDivision

/-- A scaled numerator within this error interval stays in the same quotient bin. -/
theorem ediv_eq_of_scaled_error {d radix x y : Int} (hd : 0 < d) (hr : 0 < radix)
    (lo : 0 ≤ d * y - radix * x) (hi : d * y - radix * x < radix) :
    y / radix = x / d :=
  Proofs.Numeric.JoffeFloorDivision.ediv_eq_of_scaled_error hd hr lo hi

theorem truncated_eq (x : BitVec 64) :
    (truncated x).toInt = x.toInt.tdiv 86400 :=
  Proofs.Numeric.JoffeFloorDivision.truncated_eq x

/-- Ordinary signed division agrees with floor at nonnegative inputs and exact multiples. -/
theorem truncated_eq_floor_iff (x : BitVec 64) :
    (truncated x).toInt = Int.ediv x.toInt 86400 ↔ 0 ≤ x.toInt ∨ x.toInt % 86400 = 0 := by
  change (truncated x).toInt = x.toInt / 86400 ↔ _
  simp only [truncated_eq, Int.tdiv_eq_ediv, Int.dvd_iff_emod_eq_zero, show Int.sign 86400 = 1 by decide]
  split <;> omega

theorem truncatedMulShift_eq (x : BitVec 64) :
    (truncatedMulShift x).toInt = x.toInt.tdiv 86400 :=
  Proofs.Numeric.JoffeFloorDivision.truncatedMulShift_eq x

/-- Every floor implementation agrees with Euclidean division on the full signed range. -/
theorem quotient_eq (profile : Profile) (x : BitVec 64) :
    (quotient profile x).toInt = Int.ediv x.toInt 86400 :=
  Proofs.Numeric.JoffeFloorDivision.quotient_eq profile x

theorem quotient_agree (a b : Profile) (x : BitVec 64) :
    quotient a x = quotient b x :=
  BitVec.toInt_inj.mp ((quotient_eq a x).trans (quotient_eq b x).symm)

theorem dayRemainder_eq (profile : Profile) (x : BitVec 64) :
    (dayRemainder profile x).toInt = Int.emod x.toInt 86400 :=
  Proofs.Numeric.JoffeFloorDivision.dayRemainder_eq profile x

/-- The quotient and widened remainder decompose the signed input into days
and a nonnegative second within the day. -/
theorem daySplit (profile : Profile) (x : BitVec 64) :
    x.toInt = (quotient profile x).toInt * 86400 + (dayRemainder profile x).toInt ∧
      0 ≤ (dayRemainder profile x).toInt ∧ (dayRemainder profile x).toInt < 86400 := by
  rw [quotient_eq, dayRemainder_eq]
  exact ⟨(Int.ediv_mul_add_emod _ _).symm, Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

/-- Exact guard for multiplying the floor quotient by 86400 in signed 64-bit
arithmetic before reconstructing the remainder. -/
theorem narrowProduct_iff (profile : Profile) (x : BitVec 64) :
    (-9223372036854775808 ≤ (quotient profile x).toInt * 86400 ∧
      (quotient profile x).toInt * 86400 < 9223372036854775808) ↔
    -9223372036854720000 ≤ x.toInt :=
  Proofs.Numeric.JoffeFloorDivision.narrowProduct_iff profile x

end Silmaril.Numeric.JoffeFloorDivision
