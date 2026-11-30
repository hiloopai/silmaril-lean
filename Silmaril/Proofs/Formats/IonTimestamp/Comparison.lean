module

public import Silmaril.Formats.IonTimestamp.Defs

public section

namespace Silmaril.Proofs.Formats.IonTimestamp

open Silmaril.Formats.IonTimestamp (Fraction)

private theorem log_scale (coefficient scale : Nat) (nonzero : coefficient ≠ 0) :
    Nat.log 10 (coefficient * 10 ^ scale) = Nat.log 10 coefficient + scale := by
  induction scale with
  | zero => simp
  | succ n ih =>
    have hn : coefficient * 10 ^ n ≠ 0 :=
      Nat.mul_ne_zero nonzero (Nat.pow_pos (by decide : 0 < (10 : Nat))).ne'
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.log_mul_base (by decide) hn, ih, Nat.add_assoc]

private theorem compare_common_factor (left right factor : Nat) (positive : 0 < factor) :
    compare (left * factor) (right * factor) = compare left right := by
  simp only [Nat.compare_eq_ite_lt,
    show left * factor < right * factor ↔ left < right from
      ⟨Nat.lt_of_mul_lt_mul_right, (Nat.mul_lt_mul_of_pos_right · positive)⟩,
    show right * factor < left * factor ↔ right < left from
      ⟨Nat.lt_of_mul_lt_mul_right, (Nat.mul_lt_mul_of_pos_right · positive)⟩]

private theorem compare_remove_scale (left right : Fraction) :
    compare (left.coefficient * 10 ^ (right.scale - left.scale))
      (right.coefficient * 10 ^ (left.scale - right.scale)) =
    compare (left.coefficient * 10 ^ right.scale) (right.coefficient * 10 ^ left.scale) := by
  let common := min left.scale right.scale
  have hr : right.scale - left.scale + common = right.scale := by omega
  have hl : left.scale - right.scale + common = left.scale := by omega
  rw [← compare_common_factor _ _ (10 ^ common) (Nat.pow_pos (by decide)),
    Nat.mul_assoc left.coefficient, Nat.mul_assoc right.coefficient, ← Nat.pow_add, ← Nat.pow_add,
    hr, hl]

theorem fraction_compare (left right : Fraction) :
    left.compareValue right =
      compare (left.coefficient * 10 ^ right.scale) (right.coefficient * 10 ^ left.scale) := by
  have pos (n : Nat) : 0 < 10 ^ n := Nat.pow_pos (by decide)
  unfold Fraction.compareValue
  split
  next zero =>
    rcases zero with h | h
    · rw [h, Nat.zero_mul, Nat.compare_eq_ite_lt, Nat.compare_eq_ite_lt]
      by_cases hz : right.coefficient = 0
      · simp [hz]
      · have hr := Nat.pos_of_ne_zero hz
        have hp := Nat.mul_pos hr (pos left.scale)
        simp [hr, hp]
    · rw [h, Nat.zero_mul, Nat.compare_eq_ite_lt, Nat.compare_eq_ite_lt]
      by_cases hz : left.coefficient = 0
      · simp [hz]
      · have hl := Nat.pos_of_ne_zero hz
        have hp := Nat.mul_pos hl (pos right.scale)
        simp [hl, hp]
  next nonzero =>
    have hl : left.coefficient ≠ 0 := fun h => nonzero (.inl h)
    have hr : right.coefficient ≠ 0 := fun h => nonzero (.inr h)
    dsimp only
    cases h : compare ((Nat.log 10 left.coefficient : Int) - left.scale)
        ((Nat.log 10 right.coefficient : Int) - right.scale) with
    | eq => exact compare_remove_scale left right
    | lt =>
      have lead := Int.compare_eq_lt.mp h
      apply (Nat.compare_eq_lt.mpr ?_).symm
      apply Nat.lt_of_not_ge
      intro ge
      have logs := Nat.log_mono_right (b := 10) ge
      rw [log_scale _ _ hr, log_scale _ _ hl] at logs
      omega
    | gt =>
      have lead := Int.compare_eq_gt.mp h
      apply (Nat.compare_eq_gt.mpr ?_).symm
      apply Nat.lt_of_not_ge
      intro ge
      have logs := Nat.log_mono_right (b := 10) ge
      rw [log_scale _ _ hl, log_scale _ _ hr] at logs
      omega

end Silmaril.Proofs.Formats.IonTimestamp
