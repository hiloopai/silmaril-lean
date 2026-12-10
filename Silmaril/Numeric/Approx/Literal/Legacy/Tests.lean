module

import Silmaril.Numeric.Approx.Literal.Legacy.Thms
import Silmaril.Numeric.Approx.Complex.Defs

/-! # Opt-in syntax, sign bits, precision and overflow -/

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Approx

-- Importing the laws alone must not change typeclass resolution.
example : True := by
  fail_if_success have := (inferInstance : OfScientific F32)
  fail_if_success have := (inferInstance : OfScientific F64)
  fail_if_success have := (inferInstance : OfScientific Formats.Supported80)
  trivial

open scoped Literal.Legacy

example : (-0.0 : F32).bits = 0x80000000 ∧ (-0.0 : F64).bits = 0x8000000000000000 := by
  decide +kernel

-- Just above the binary32 midpoint. A binary64 intermediate would lose the last digit.
example : (1.000000059604644775390626 : F32).bits = 0x3f800001 := by decide +kernel
example : (-1e-400 : F64).bits = 0x8000000000000000 := by decide +kernel
example : (1e39 : F32).bits = 0x7f800000 ∧ (-1e309 : F64).bits = 0xfff0000000000000 := by
  decide +kernel

-- Rectangular negation also toggles the sign of the imaginary zero.
example : (1.25 : Rect F32) = ⟨1.25, 0⟩ := rfl
example : (-1.25 : Rect F64) = ⟨-1.25, -0⟩ := rfl
example : (-1.25 : Rect F64).im.bits = 0x8000000000000000 := by decide +kernel

example (s : Bool) (e : Nat) :
    (Binary32.equivF32.symm (-(OfScientific.ofScientific 0 s e : F32))).datum =
      .fin true 0 :=
  ((Literal.mk true 0 s e).radixTwo_zero (Literal.f32_spec _) rfl).1

example (l : Literal) (h : (l.binary .binary64 .nearestTiesToEven).flags.overflow) :
    (Binary64.equivF64.symm l.notationValue).datum = .inf l.neg :=
  ((l.radixTwo_overflow l.f64_spec).2 h).1

-- The integer just above 2^53 survives at full x87 precision.
example : (9007199254740993.0 : Formats.Supported80).raw.datum = .fin false 9007199254740993 :=
  by decide +kernel

example (s : Bool) (e : Nat) (mode : RoundingMode) :
    let out := (Literal.mk true 0 s e).supported80 mode
    out.value.raw.datum = .fin true 0 ∧ out.flags = {} :=
  (Literal.mk true 0 s e).radixTwo_zero (Literal.supported80_spec _ mode).2 rfl

example : (1e5000 : Formats.Supported80).raw.datum = .inf false := by decide +kernel

example (l : Literal) (h : (l.supported80 .towardZero).flags.overflow) :
    (l.supported80 .towardZero).value.raw.datum = .fin l.neg Std.BinFormat.x87Extended.maxFinite :=
  ((l.radixTwo_overflow (l.supported80_spec .towardZero).2).2 h).1
