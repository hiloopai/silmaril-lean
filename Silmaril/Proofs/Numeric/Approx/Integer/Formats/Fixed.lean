module

public import Silmaril.Proofs.Numeric.Approx.Integer.Formats.Images

public section

namespace Silmaril.Proofs.Numeric.Approx.Integer

open Silmaril.Numeric Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Formats

variable (F : FixedPoint.Format)

private theorem coefficient (z : ℤ) : ((z * 2 ^ F.fracBits : ℤ) : ℚ) * F.step = z := by
  simp [FixedPoint.Format.step, zpow_neg]

theorem fixed_round?_eq_checked (m : Ieee754.RoundingMode) (z : ℤ) :
    FixedPoint.Number.round? F m z = checkedFixedInt F z := by
  have h : (z : ℚ) / F.step = (z * 2 ^ F.fracBits : ℤ) :=
    (div_eq_iff F.step_pos.ne').mpr (coefficient F z).symm
  simp only [FixedPoint.Number.round?, FixedPoint.Format.roundedRaw, checkedFixedInt,
    FixedPoint.Number.ofRat?, h, Ieee754.FlagSpec.roundInt_intCast, Int.floor_intCast,
    coefficient, ↓reduceIte]

private theorem fixed_bounds (z : ℤ) :
    ExactInt (FixedPoint.Number F) z ↔
      F.storage.minValue * F.step ≤ (z : ℚ) ∧ (z : ℚ) ≤ F.storage.maxValue * F.step := by
  rw [exactInt_iff_contains]
  change (Quantized.fixed F).Contains z ↔ _
  constructor
  · exact fun h => h.bounds
  · rintro ⟨hl, hu⟩
    let k := z * 2 ^ F.fracBits
    have he : (k : ℚ) * F.step = z := coefficient F z
    rw [← he] at hl hu
    exact ⟨k, Int.cast_le.mp (le_of_mul_le_mul_right hl F.step_pos),
      Int.cast_le.mp (le_of_mul_le_mul_right hu F.step_pos), he.symm⟩

theorem fixed_exactInt_iff (z : ℤ) :
    ExactInt (FixedPoint.Number F) z ↔ -(fixedLower F : ℤ) ≤ z ∧ z ≤ fixedUpper F := by
  let zero : FixedPoint.Number F := ⟨⟨0⟩⟩
  have hz : zero.toRat = 0 := by
    simp [zero, FixedPoint.Number.toRat, FixedPoint.Number.raw, Silmaril.Numeric.Integer.toInt]
    split <;> simp
  have h₀ := zero.toRat_bounds
  rw [hz] at h₀
  rw [fixed_bounds, fixedLower, fixedUpper, neg_mul, Int.natCast_floor_eq_floor (neg_nonneg.mpr h₀.1),
    Int.natCast_floor_eq_floor h₀.2, neg_le, Int.le_floor, Int.le_floor, Int.cast_neg, neg_le_neg_iff]

theorem fixed_exactIntRange :
    ExactIntRange (FixedPoint.Number F) (fixedLower F) (fixedUpper F) := by
  constructor <;> apply (intRun_finite _).mpr <;> constructor
  all_goals simp only [fixed_exactInt_iff]; omega

theorem fixed_checked (z : ℤ) :
    checkedFixedInt F z ≠ none ↔ ExactInt (FixedPoint.Number F) z := by
  rw [ExactInt, representable_finite_iff]
  change _ ↔ ∃ x : FixedPoint.Number F, (x.toRat : ℝ) = z
  simp only [checkedFixedInt, Option.ne_none_iff_exists', FixedPoint.Number.ofRat?_eq_some_iff]
  rw [← Rat.cast_intCast (α := ℝ) z]
  simp only [Rat.cast_inj, eq_comm]

theorem fixed_roundTrips {z : ℤ} (h : checkedFixedInt F z ≠ none) :
    RoundTrips (checkedFixedInt F) z := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp h
  have he := (FixedPoint.Number.ofRat?_eq_some_iff _ x).mp hx
  unfold RoundTrips observeInt
  rw [hx]
  change some (Value.finite (x.toRat : ℝ)) = _
  simp [← he]

end Silmaril.Proofs.Numeric.Approx.Integer
