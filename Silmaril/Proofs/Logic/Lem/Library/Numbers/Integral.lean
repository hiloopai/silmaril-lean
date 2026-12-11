module

public import Silmaril.Logic.Lem.Library.Numbers.Integral

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Proofs

/-- Characterization by the signed remainder bounds of HOL4 INT_DIVISION
and Isabelle's int_div_pos_eq and int_div_neg_eq, independent of the quotient algorithm. -/
theorem floor_iff (x y q r : Int) (hy : y ≠ 0) :
    (x.fdiv y = q ∧ x.fmod y = r) ↔
      x = q * y + r ∧ (if 0 < y then 0 ≤ r ∧ r < y else y < r ∧ r ≤ 0) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨(Int.fdiv_mul_add_fmod x y).symm, ?_⟩
    split
    · exact ⟨Int.fmod_nonneg_of_pos x ‹_›, Int.fmod_lt_of_pos x ‹_›⟩
    · have h : 0 < -y := by omega
      have lo := Int.fmod_nonneg_of_pos (-x) h
      have hi := Int.fmod_lt_of_pos (-x) h
      rw [Int.neg_fmod_neg] at lo hi
      omega
  · rintro ⟨eq, bounds⟩
    have rem : x.fmod y = r := by
      rw [eq, Int.mul_add_fmod_self_right]
      split at bounds
      · exact Int.fmod_eq_of_lt bounds.1 bounds.2
      · have h : (-r).fmod (-y) = -r := Int.fmod_eq_of_lt (by omega) (by omega)
        rw [Int.neg_fmod_neg] at h
        omega
    have id := Int.fdiv_mul_add_fmod x y
    exact ⟨(Int.mul_eq_mul_right_iff hy).mp (by omega), rem⟩

end Silmaril.Logic.Lem.Library.Numbers.Proofs
