module

public import Silmaril.Numeric.FixedPoint.Arithmetic.Defs
public import Silmaril.Numeric.FixedPoint.Thms
import Silmaril.Proofs.Numeric.FixedPoint.Arithmetic.Operations

/-! # Arithmetic contracts for Q-format words -/

public section

namespace Silmaril.Numeric.FixedPoint.Number

open Ieee754 (RoundingMode)
open Ieee754.FlagSpec (roundAt)

variable {A B C G : Format}

/-- On one format the decoded order respects word equality by injectivity. -/
instance : LinearOrder (Number A) := LinearOrder.lift' toRat toRat_injective

theorem compareValue_eq_iff (x : Number A) (y : Number B) :
    x.compareValue y = .eq ↔ x.toRat = y.toRat :=
  compare_eq_iff_eq

theorem compareValue_lt_iff (x : Number A) (y : Number B) :
    x.compareValue y = .lt ↔ x.toRat < y.toRat :=
  compare_lt_iff_lt

theorem compareValue_self_format (x y : Number A) : x.compareValue y = compare x y := rfl

theorem narrow_checked_iff (r : Int) (z : Number G) :
    narrow G r = .ok z ↔ ofRaw? G r = some z :=
  Proofs.Numeric.FixedPoint.Arithmetic.narrow_checked_iff r z

theorem narrow_error_iff (G : Format) (r : Int) (p : Overflow) (e : Error) :
    narrow G r p = .error e ↔ p = .checked ∧ e = .overflow ∧
      (r < G.storage.minValue ∨ G.storage.maxValue < r) :=
  Proofs.Numeric.FixedPoint.Arithmetic.narrow_error_iff G r p e

theorem narrow_agrees {r : Int} {z : Number G} (h : narrow G r = .ok z) (p : Overflow) :
    narrow G r p = .ok z :=
  Proofs.Numeric.FixedPoint.Arithmetic.narrow_agrees h p

theorem quantize_checked_iff (q : ℚ) (mode : RoundingMode) (z : Number G) :
    quantize G mode q = .ok z ↔ roundAt mode (-(G.fracBits : ℤ)) q = z.toRat :=
  (narrow_checked_iff _ z).trans (round?_eq_some_iff q mode z)

theorem quantize_nearest_error {q : ℚ} {z : Number G} {mode : RoundingMode}
    (hm : mode = .nearestTiesToEven ∨ mode = .nearestTiesToAway)
    (h : quantize G mode q = .ok z) : |z.toRat - q| ≤ G.step / 2 :=
  round?_nearest_error hm ((narrow_checked_iff _ z).mp h)

/-- A value on the target grid only needs narrowing. -/
theorem quantize_grid (G : Format) (mode : RoundingMode) (r : Int) (p : Overflow) :
    quantize G mode (r * G.step) p = narrow G r p := by
  simp [quantize, Format.roundedRaw, G.step_pos.ne']

theorem neg_self_format (x : Number A) (mode : RoundingMode) (p : Overflow) :
    x.neg A mode p = narrow A (-x.raw) p := by
  simpa [neg, toRat] using quantize_grid A mode (-x.raw) p

theorem abs_self_format (x : Number A) (mode : RoundingMode) (p : Overflow) :
    x.abs A mode p = narrow A |x.raw| p := by
  simpa [abs, toRat, abs_mul, abs_of_pos A.step_pos] using quantize_grid A mode |x.raw| p

theorem add_self_format (x y : Number A) (mode : RoundingMode) (p : Overflow) :
    x.add y A mode p = narrow A (x.raw + y.raw) p := by
  simpa [add, toRat, add_mul] using quantize_grid A mode (x.raw + y.raw) p

theorem sub_self_format (x y : Number A) (mode : RoundingMode) (p : Overflow) :
    x.sub y A mode p = narrow A (x.raw - y.raw) p := by
  simpa [sub, toRat, sub_mul] using quantize_grid A mode (x.raw - y.raw) p

private theorem product_step (h : G.fracBits = A.fracBits + B.fracBits) :
    G.step = A.step * B.step := by
  rw [Format.step, h, Nat.cast_add, neg_add, zpow_add₀ (by decide : (2 : ℚ) ≠ 0)]
  rfl

/-- Retaining the full product scale eliminates rounding, regardless of signedness. -/
theorem mul_product_scale (x : Number A) (y : Number B) (G : Format)
    (h : G.fracBits = A.fracBits + B.fracBits) (mode : RoundingMode) (p : Overflow) :
    x.mul y G mode p = narrow G (x.raw * y.raw) p := by
  rw [mul, toRat, toRat, mul_mul_mul_comm, ← Int.cast_mul, ← product_step h, quantize_grid]

theorem mul_checked_iff (x : Number A) (y : Number B) (mode : RoundingMode) (z : Number G) :
    x.mul y G mode = .ok z ↔ roundAt mode (-(G.fracBits : ℤ)) (x.toRat * y.toRat) = z.toRat :=
  quantize_checked_iff _ mode z

theorem mul_nearest_error {x : Number A} {y : Number B} {z : Number G} {mode : RoundingMode}
    (hm : mode = .nearestTiesToEven ∨ mode = .nearestTiesToAway)
    (h : x.mul y G mode = .ok z) : |z.toRat - x.toRat * y.toRat| ≤ G.step / 2 :=
  quantize_nearest_error hm h

theorem div_checked_iff (x : Number A) (y : Number B) (mode : RoundingMode) (z : Number G) :
    x.div y G mode = .ok z ↔ y.toRat ≠ 0 ∧
      roundAt mode (-(G.fracBits : ℤ)) (x.toRat / y.toRat) = z.toRat := by
  by_cases h : y.toRat = 0 <;> simp [div, h, quantize_checked_iff]

theorem div_nearest_error {x : Number A} {y : Number B} {z : Number G} {mode : RoundingMode}
    (hm : mode = .nearestTiesToEven ∨ mode = .nearestTiesToAway)
    (h : x.div y G mode = .ok z) : |z.toRat - x.toRat / y.toRat| ≤ G.step / 2 := by
  rw [← ((div_checked_iff x y mode z).mp h).2]
  exact G.grid_nearest_error hm _

theorem recip_checked_iff (x : Number A) (mode : RoundingMode) (z : Number G) :
    x.recip G mode = .ok z ↔ x.toRat ≠ 0 ∧
      roundAt mode (-(G.fracBits : ℤ)) x.toRat⁻¹ = z.toRat := by
  by_cases h : x.toRat = 0 <;> simp [recip, h, quantize_checked_iff]

theorem div_zero_iff (x : Number A) (y : Number B) (G : Format) (mode : RoundingMode)
    (p : Overflow) : x.div y G mode p = .error .divisionByZero ↔ y.toRat = 0 := by
  by_cases h : y.toRat = 0 <;> simp [div, h, quantize, narrow_error_iff]

theorem recip_zero_iff (x : Number A) (G : Format) (mode : RoundingMode) (p : Overflow) :
    x.recip G mode p = .error .divisionByZero ↔ x.toRat = 0 := by
  by_cases h : x.toRat = 0 <;> simp [recip, h, quantize, narrow_error_iff]

theorem fma_checked_iff (x : Number A) (y : Number B) (a : Number C) (mode : RoundingMode)
    (z : Number G) :
    x.fma y a G mode = .ok z ↔
      roundAt mode (-(G.fracBits : ℤ)) (x.toRat * y.toRat + a.toRat) = z.toRat :=
  quantize_checked_iff _ mode z

theorem fma_nearest_error {x : Number A} {y : Number B} {a : Number C} {z : Number G}
    {mode : RoundingMode} (hm : mode = .nearestTiesToEven ∨ mode = .nearestTiesToAway)
    (h : x.fma y a G mode = .ok z) : |z.toRat - (x.toRat * y.toRat + a.toRat)| ≤ G.step / 2 :=
  quantize_nearest_error hm h

/-- The unbounded coefficient sum is an exact accumulator, including the empty sum. -/
theorem dotRaw_value (xs : List (Number A × Number B)) :
    dotRaw xs * (A.step * B.step) = (xs.map fun p => p.1.toRat * p.2.toRat).sum :=
  Proofs.Numeric.FixedPoint.Arithmetic.dotRaw_value xs

theorem dot_product_scale (xs : List (Number A × Number B)) (G : Format)
    (h : G.fracBits = A.fracBits + B.fracBits) (mode : RoundingMode) (p : Overflow) :
    dot xs G mode p = narrow G (dotRaw xs) p := by
  rw [dot, ← product_step h, quantize_grid]

theorem dot_checked_iff (xs : List (Number A × Number B)) (mode : RoundingMode) (z : Number G) :
    dot xs G mode = .ok z ↔
      roundAt mode (-(G.fracBits : ℤ)) (xs.map fun p => p.1.toRat * p.2.toRat).sum = z.toRat := by
  rw [dot, dotRaw_value, quantize_checked_iff]

theorem integral_checked_iff (x : Number A) (mode : RoundingMode) (z : Number G) :
    x.integral G mode = .ok z ↔ z.toRat = x.roundInt mode :=
  Proofs.Numeric.FixedPoint.Arithmetic.integral_checked_iff x mode z

theorem sqrt_negative_iff (x : Number A) (G : Format) (mode : RoundingMode) (p : Overflow) :
    x.sqrt G mode p = .error .negativeSqrt ↔ x.toRat < 0 := by
  by_cases h : x.toRat < 0 <;> simp [sqrt, h, narrow_error_iff]

theorem sqrt_checked_iff (x : Number A) (mode : RoundingMode) (z : Number G) :
    x.sqrt G mode = .ok z ↔ 0 ≤ x.toRat ∧
      roundAt mode (-(G.fracBits : ℤ)) (Real.sqrt x.toReal) = z.toReal :=
  Proofs.Numeric.FixedPoint.Arithmetic.sqrt_checked_iff x mode z

theorem sqrt_nearest_error {x : Number A} {z : Number G} {mode : RoundingMode}
    (hm : mode = .nearestTiesToEven ∨ mode = .nearestTiesToAway)
    (h : x.sqrt G mode = .ok z) : |z.toReal - Real.sqrt x.toReal| ≤ (G.step : ℝ) / 2 := by
  rw [← ((sqrt_checked_iff x mode z).mp h).2, Format.step, Ieee754.FlagSpec.two_zpow_ratCast]
  exact G.grid_nearest_error hm _

end Silmaril.Numeric.FixedPoint.Number
