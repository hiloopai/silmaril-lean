module

import Silmaril.Numeric.Approx.Formats.ExactViews.Thms

/-! # Exact projection, exceptional encodings and guarded rounding -/

open Silmaril.Numeric Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Formats
open Silmaril.Numeric.Ieee754

-- The instances are deliberately asymmetric.
example : True := by
  fail_if_success have : GeneralExactView Decimal64 Dyadic := inferInstance
  fail_if_success have : GeneralView DoubleDouble := inferInstance
  fail_if_success have : GeneralView X87Extended80 := inferInstance
  fail_if_success have : HasFormat FiniteDoubleDouble := inferInstance
  trivial

example {F : Std.Interchange} (x : Binary F) :
    toValue (toGeneralExact x : General Exact.Decimal) = toValue x :=
  GeneralExactView.coherent (κ := Exact.Decimal) x

example : (toGeneralExact (⟨0x8001⟩ : Binary16) : General Dyadic) =
    .num (Extended.finite (Exact.Dyadic.ofScaled (-1) (-24))) := by decide +kernel
example : (toGeneralExact (⟨0xbfa00000⟩ : F32) : General Exact.Decimal) =
    .num (Extended.finite (Exact.Decimal.ofScaled (-125) (-2))) := by decide +kernel
example : (toGeneralExact (⟨0x7ff0000000000000⟩ : F64) : General Dyadic) = ⊤ := by decide +kernel
example : (toGeneralExact (⟨0xff800000⟩ : F32) : General Dyadic) = ⊥ := by decide +kernel
example : (toGeneralExact (⟨0xfff000000000002a⟩ : F64) : General Exact.Decimal) = .nan :=
  by decide +kernel
example : (toGeneralExact (⟨0x80000000⟩ : Binary32) : General Dyadic) =
    toGeneralExact (⟨0⟩ : Binary32) := by decide +kernel

private def x87 : Supported80 := ⟨⟨0xbfff, 0x8000000000000001⟩, by decide +kernel⟩
example : (toGeneralExact x87 : General Dyadic) =
    .num (Extended.finite (Exact.Dyadic.ofScaled (-(2 ^ 63 + 1)) (-63))) := by decide +kernel
private def snan : Supported80 := ⟨⟨0x7fff, 0x8000000000000007⟩, by decide +kernel⟩
example : (toGeneralExact snan : General Exact.Decimal) = .nan ∧
    snan.raw.significand = 0x8000000000000007 := by decide +kernel

example : (toGeneralExact (0.10 : Decimal32) : General Exact.Decimal) =
    .num (Extended.finite (Exact.Decimal.ofScaled 1 (-1))) := by decide +kernel
example : (toGeneralExact (Decimal.nan true true ⟨17, by decide⟩ : Decimal32) :
    General Exact.Decimal) = .nan := by decide +kernel
example : decimalBudget .decimal32 .nearestTiesToAway (-1 / 3) = (10 : ℚ) ^ (-7 : ℤ) / 2 :=
  by decide +kernel
example : decimalBudget .decimal32 .towardNegative (10 ^ (-102 : ℤ)) = (10 : ℚ) ^ (-101 : ℤ) :=
  by decide +kernel

-- Cancellation preserves the unnormalized pair. Neither word is privileged.
private def cancel : FiniteDoubleDouble :=
  ⟨⟨⟨0x3ff0000000000000⟩, ⟨0xbff0000000000000⟩⟩, by decide +kernel⟩
example : FiniteDoubleDouble.ofRaw? cancel.raw = some cancel ∧
    (toExact cancel : Dyadic) = 0 ∧ (toExact cancel : Exact.Decimal) = 0 := by decide +kernel
example : FiniteDoubleDouble.ofRaw? ⟨⟨0x7ff0000000000000⟩, ⟨0⟩⟩ = none ∧
    FiniteDoubleDouble.ofRaw? ⟨⟨0⟩, ⟨0xfff0000000000001⟩⟩ = none := by decide +kernel

-- A low word far below the binary64 spacing survives unchanged.
private def sparse : FiniteDoubleDouble :=
  ⟨⟨⟨0x3ff0000000000000⟩, ⟨0x3370000000000000⟩⟩, by decide +kernel⟩
example : (toExact sparse : ℚ) = 1 + (2 : ℚ) ^ (-200 : ℤ) := by decide +kernel
example (x : FiniteDoubleDouble) :
    toValue (toGeneralExact x : General Dyadic) = toValue x :=
  GeneralExactView.coherent (κ := Dyadic) x

example (F : DecimalFormat) (mode : RoundingMode) (q : ℚ) (hq : |q| ≤ F.maxFinite.value) :
    ∃ r : ℝ, toValue (Decimal.ofRatWith (F := F) mode q).value = Value.finite r ∧
      |r - q| ≤ (decimalBudget F mode q : ℝ) := by
  obtain ⟨y, r, hy, hv, he⟩ := (decimal_error F mode).real hq
  cases Option.some.inj hy
  exact ⟨r, hv, he⟩
