module

public import Silmaril.Numeric.Approx.Literal.Defs
public import Silmaril.Numeric.Approx.Core.Thms
public import Silmaril.Numeric.Exact.Thms

/-! # Signs, exact representations and scalar notation -/

public section

namespace Silmaril.Numeric.Approx.Literal

open Ieee754.Std

variable (l : Literal)

theorem magnitude_nonneg : 0 ≤ l.magnitude := by unfold magnitude; positivity

@[simp] theorem abs_value : |l.value| = l.magnitude := by
  unfold value signed
  split <;> simp [abs_of_nonneg l.magnitude_nonneg]

@[simp] theorem value_eq_zero : l.value = 0 ↔ l.m = 0 := by
  rw [← abs_eq_zero, abs_value]
  simp [magnitude, ne_of_gt (show 0 < (10 : ℚ) ^ l.exponent by positivity)]

theorem value_neg_iff : l.value < 0 ↔ l.neg = true ∧ l.m ≠ 0 := by
  have h := l.magnitude_nonneg
  have hz := l.value_eq_zero
  unfold value signed at *; split at * <;> grind

theorem value_pos_iff : 0 < l.value ↔ l.neg = false ∧ l.m ≠ 0 := by
  have h := l.magnitude_nonneg
  have hz := l.value_eq_zero
  unfold value signed at *; split at * <;> grind

@[simp] theorem exact_toRat : l.exact.toRat = l.value := by
  unfold exact value signed magnitude
  split <;> simp

theorem notation_rat : (l.notationValue : ℚ) = l.value := by
  unfold notationValue value signed magnitude exponent
  rw [Rat.ofScientific_def']

theorem notation_real : (l.notationValue : ℝ) = (l.value : ℝ) := by
  rw [← l.notation_rat]
  unfold notationValue
  split <;> simp [Rat.cast_ofScientific]

theorem contains_iff {α : Type*} [GeneralView α] (x : α) :
    l.Contains x ↔ toValue x = Value.finite l.value := by
  simp [Contains, eq_comm]

theorem contains_exact : l.Contains l.exact := by
  rw [contains_iff, toValue_of_real, toReal_decimal, Exact.Decimal.toReal, exact_toRat]

theorem dyadic_iff (x : Dyadic) :
    Exact.Dyadic.ofRat? l.value = some x ↔ l.Contains x := by
  rw [Exact.Dyadic.ofRat?_eq_some_iff]
  simp [contains_iff, toValue_of_real, Dyadic.toReal, eq_comm]

end Silmaril.Numeric.Approx.Literal
