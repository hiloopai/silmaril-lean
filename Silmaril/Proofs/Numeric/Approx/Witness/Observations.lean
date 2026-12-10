module

public import Silmaril.Numeric.Approx.Witness.Defs
import Silmaril.Numeric.Approx.Core.Thms
import Silmaril.Proofs.Numeric.Approx.Witness.Propagation

/-! Refinement of four-way comparison and the zero set of the conservative error. -/

public section

namespace Silmaril.Proofs.Numeric.Approx.Witness

open Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Witness

variable {A B : Type*}

private theorem compare_rat (x y : General ℚ) :
    compareNum x y = compareNum (toValue x) (toValue y) := by
  cases x <;> cases y <;> try rfl
  rename_i a b
  have h : StrictMono (toExtended (α := Extended ℚ)) :=
    Rat.cast_strictMono.withTop_map.withBot_map
  simp only [toValue_num, compareNum, h.lt_iff_lt]

theorem compare?_spec [GeneralView A] [GeneralView B] [GeneralExactView A ℚ] [GeneralExactView B ℚ]
    (x : A) (y : B) : compare? x y = compareNum (toValue x) (toValue y) := by
  unfold compare?
  rw [compare_rat, GeneralExactView.coherent, GeneralExactView.coherent]

theorem compare_cases (x y : Value) :
    (compareNum x y = some .lt ↔ Value.ordered (· < ·) x y) ∧
    (compareNum x y = some .eq ↔ Value.ordered (· = ·) x y) ∧
    (compareNum x y = some .gt ↔ Value.ordered (· < ·) y x) ∧
    (compareNum x y = none ↔ x = .nan ∨ y = .nan) := by
  cases x <;> cases y <;> simp [compareNum, Value.ordered]
  rename_i a b
  rcases lt_trichotomy a b with h | h | h
  · simp [h, not_lt.mpr h.le, h.ne]
  · simp [h]
  · simp [h, not_lt.mpr h.le, h.ne']

theorem valueError_eq_zero (u v : Value) :
    valueError u v = 0 ↔ Value.ordered (· = ·) u v := by
  rcases u with (_ | (_ | a)) | _ <;> rcases v with (_ | (_ | x)) | _ <;>
    simp [valueError, Value.ordered, ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero,
      EReal, WithBot, WithTop]

theorem comparisonCorrect_of_margin [GeneralView A] [GeneralView B] [SymbolicView A] [SymbolicView B]
    {u : A} {v : B} {a b x y ex ey : ℝ} (hx : Finite u a x ex) (hy : Finite v b y ey)
    (h : ex + ey < |a - b|) : ComparisonCorrect u v := by
  unfold ComparisonCorrect
  rw [hx.approx_eq, hy.approx_eq, hx.actual_eq, hy.actual_eq]
  simp only [Value.finite, compareNum, EReal.coe_lt_coe_iff]
  rcases lt_abs.mp h with h | h
  · rw [add_comm] at h
    obtain ⟨hab, hxy⟩ := lt_of_margin hy.bound hx.bound h
    simp [hab, hxy, not_lt.mpr hab.le, not_lt.mpr hxy.le]
  · rw [neg_sub] at h
    obtain ⟨hab, hxy⟩ := lt_of_margin hx.bound hy.bound h
    simp [hab, hxy]

end Silmaril.Proofs.Numeric.Approx.Witness
