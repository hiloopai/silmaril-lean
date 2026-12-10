module

import Silmaril.Numeric.Approx.Formats.Thms

/-! # Kernel checks for observations, precision changes and conversion guards -/

open Silmaril.Numeric Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Formats
open Silmaril.Numeric.Ieee754

example : True := by
  fail_if_success have : GeneralView X87Extended80 := inferInstance
  fail_if_success have : RealView F64 := inferInstance
  fail_if_success have : ExtendedView Binary32 := inferInstance
  fail_if_success have : StandardNaN (FixedPoint.Number .q1_15) := inferInstance
  trivial

private def single := Floating.binary .binary32
example : single.qmin = -149 ∧ single.digitsAt (-150) = 0 ∧ single.digitsAt (-149) = 1 ∧
    single.digitsAt (-127) = 23 ∧ single.digitsAt (-126) = 24 ∧ single.digitsAt 128 = 0 :=
  by decide +kernel
example : (Floating.binary .x87Extended).qmin = -16445 ∧
    (Floating.binary .x87PrecisionDouble).precision = 53 := by decide +kernel
example : (Floating.decimal .decimal64).qmin = -398 ∧
    (Floating.decimal .decimal64).digitsAt (-384) = 15 := by decide +kernel

example : (toGeneralExact (⟨1⟩ : F32) : General ℚ) =
    .num (Extended.finite (2 ^ (-149 : ℤ))) := by decide +kernel
example : (toGeneralExact (⟨0xfff0000000000000⟩ : F64) : General ℚ) = ⊥ := by decide +kernel
example : (toGeneralExact (⟨0x7ff0000000000001⟩ : F64) : General ℚ) = .nan := by decide +kernel
example (x : F64) : Binary64.equivF64 (Binary64.equivF64.symm x) = x := rfl

private def pzero : Binary32 := ⟨0⟩
private def nzero : Binary32 := ⟨0x80000000⟩
private def snan : Binary32 := ⟨0xff800001⟩
example : pzero ≠ nzero ∧ OrderedEq pzero nzero := by
  rw [binary_equal]
  decide +kernel
example : ¬ OrderedEq snan snan := by rw [binary_equal]; decide +kernel
example : ¬ OrderedLT snan nzero := by
  change ¬ OrderedLT snan.datum nzero.datum
  rw [datum_orderedLT]
  decide +kernel

private def pseudo : X87Extended80 := ⟨0, 0x8000000000000001⟩
private def snan80 : Supported80 := ⟨⟨0xFFFF, 0x8000000000000001⟩, by decide +kernel⟩
example : (Supported80.ofRaw? pseudo).map Supported80.raw = some pseudo := by decide +kernel
example : Supported80.ofRaw? ⟨1, 1⟩ = none ∧ Supported80.ofRaw? ⟨0x7FFF, 0⟩ = none ∧
    Supported80.ofRaw? ⟨0x7FFF, 1⟩ = none := by decide +kernel
example : (toGeneralExact snan80 : General ℚ) = .nan ∧
    snan80.raw.toBits = 0xFFFF8000000000000001#80 := by decide +kernel

example : (toGeneralExact (-1.25 : Decimal32) : General ℚ) =
    .num (Extended.finite (-5 / 4)) := by decide +kernel
example (x : FixedPoint.Number .q1_15) :
    toReal (toExact x : Dyadic) = toReal (toExact x : Silmaril.Numeric.Exact.Decimal) := rfl
example : ((FixedPoint.Number.ofRawWrapping .q1_15 (-1)).rescale? .uq0_8
    .towardNegative) = none := by decide +kernel

-- A tiny nearest-even tie rounds to zero. A tiny magnitude still has an absolute budget.
example : (Binary.ofRatWith (F := .binary32) .nearestTiesToEven (2 ^ (-150 : ℤ))).value =
    pzero := by decide +kernel
example : Precision.errorBound .binary32 (2 ^ (-150 : ℤ)) = 2 ^ (-150 : ℤ) := by decide +kernel
example : (Binary.ofRatWith (F := .binary16) .nearestTiesToEven 65536).flags.overflow :=
  by decide +kernel

example (q : ℚ) : Representable Supported80 (Value.finite q) ↔
    (Floating.binary .x87Extended).Contains q := rational_image Supported80 q
example (q : ℚ) : Representable F64 (Value.finite q) ↔
    (Floating.binary .binary64).Contains q := rational_image F64 q
example (q : ℚ) (h : |q| ≤ Std.Interchange.binary32.fmt.maxFinite) :
    ∃ r : ℚ, toValue (Binary32.equivF32 (Binary.ofRatWith .nearestTiesToEven q).value) =
      Value.finite r ∧ |r - q| ≤ Precision.errorBound .binary32 |q| := by
  obtain ⟨y, r, hy, hv, he⟩ := binary_error .binary32 q h
  cases Option.some.inj hy
  exact ⟨r, hv, he⟩
