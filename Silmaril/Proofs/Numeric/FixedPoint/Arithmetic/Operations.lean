module

public import Silmaril.Numeric.FixedPoint.Arithmetic.Defs
public import Silmaril.Numeric.FixedPoint.Thms
import Mathlib.Tactic.Ring

public section

namespace Silmaril.Proofs.Numeric.FixedPoint.Arithmetic

open Silmaril.Numeric Silmaril.Numeric.FixedPoint Number
open Ieee754 (RoundingMode)
open Ieee754.FlagSpec (roundAt)

variable {A B G : Format}

theorem narrow_checked_iff (r : Int) (z : Number G) :
    narrow G r = .ok z ↔ ofRaw? G r = some z := by
  cases h : ofRaw? G r <;> simp [narrow, h]

theorem narrow_error_iff (G : Format) (r : Int) (p : Overflow) (e : Error) :
    narrow G r p = .error e ↔ p = .checked ∧ e = .overflow ∧
      (r < G.storage.minValue ∨ G.storage.maxValue < r) := by
  rw [← ofRaw?_eq_none_iff]
  cases p <;> cases h : ofRaw? G r <;> simp [narrow, h, eq_comm]

theorem narrow_agrees {r : Int} {z : Number G} (h : narrow G r = .ok z) (p : Overflow) :
    narrow G r p = .ok z := by
  obtain ⟨hw, hs⟩ := ofRaw?_agrees ((narrow_checked_iff r z).mp h)
  cases p
  · exact h
  · simp [narrow, hw]
  · simp [narrow, hs]

theorem dotRaw_value (xs : List (Number A × Number B)) :
    dotRaw xs * (A.step * B.step) = (xs.map fun p => p.1.toRat * p.2.toRat).sum := by
  induction xs with
  | nil => simp [dotRaw]
  | cons p xs ih =>
    simp only [dotRaw, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul] at *
    rw [add_mul, ih]
    simp only [toRat]
    ring

theorem integral_checked_iff (x : Number A) (mode : RoundingMode) (z : Number G) :
    x.integral G mode = .ok z ↔ z.toRat = x.roundInt mode := by
  rw [integral, narrow_checked_iff, ofRaw?_eq_some_iff]
  have h : (2 : ℚ) ^ G.fracBits ≠ 0 := pow_ne_zero _ (by decide)
  simp only [toRat, Format.step, zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_eq_iff h]
  rw [eq_comm]
  exact_mod_cast Iff.rfl

theorem sqrt_checked_iff (x : Number A) (mode : RoundingMode) (z : Number G) :
    x.sqrt G mode = .ok z ↔ 0 ≤ x.toRat ∧
      roundAt mode (-(G.fracBits : ℤ)) (Real.sqrt x.toReal) = z.toReal := by
  by_cases hx : 0 ≤ x.toRat
  · rw [sqrt, ite_eq_right (not_lt.mpr hx), narrow_checked_iff, ofRaw?_eq_some_iff]
    simp only [hx, true_and, toReal, Ieee754.FlagSpec.roundAt_sqrt _ _ hx, Rat.cast_inj]
    change _ ↔ (sqrtRaw G mode x.toRat : ℚ) * G.step = (z.raw : ℚ) * G.step
    simp [G.step_pos.ne']
  · simp [sqrt, lt_of_not_ge hx, hx]

end Silmaril.Proofs.Numeric.FixedPoint.Arithmetic
