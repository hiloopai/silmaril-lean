module

public import Silmaril.Numeric.Approx.Literal.Legacy.Defs
public import Silmaril.Numeric.Approx.Literal.Scalar.Thms
import Silmaril.Proofs.Numeric.Approx.Literal.Legacy.Overflow

/-! # Agreement with signed delivery, including zeros and overflow -/

public section

namespace Silmaril.Numeric.Approx.Literal

open Ieee754 Formats
open scoped Legacy

variable (l : Literal)

/-- These are equalities of encodings, also for negative zero. -/
theorem f32_notation :
    (l.notationValue : F32) = Binary32.equivF32 (l.binary .binary32 .nearestTiesToEven).value := by
  rw [← l.binary_notation]
  rcases l with ⟨_ | _, m, s, e⟩ <;> rfl

theorem f64_notation :
    (l.notationValue : F64) = Binary64.equivF64 (l.binary .binary64 .nearestTiesToEven).value := by
  rw [← l.binary_notation]
  rcases l with ⟨_ | _, m, s, e⟩ <;> rfl

theorem f32_spec :
    Std.RoundSpec .binary32 .afterRounding .nearestTiesToEven l.neg l.magnitude
      (Binary32.equivF32.symm l.notationValue).datum (l.binary .binary32 .nearestTiesToEven).flags := by
  rw [l.f32_notation, Equiv.symm_apply_apply]
  exact l.binary_spec .nearestTiesToEven .binary32

theorem f64_spec :
    Std.RoundSpec .binary64 .afterRounding .nearestTiesToEven l.neg l.magnitude
      (Binary64.equivF64.symm l.notationValue).datum (l.binary .binary64 .nearestTiesToEven).flags := by
  rw [l.f64_notation, Equiv.symm_apply_apply]
  exact l.binary_spec .nearestTiesToEven .binary64

theorem supported80_notation (m : Nat) (s : Bool) (e : Nat) :
    (OfScientific.ofScientific m s e : Supported80) =
      ((Literal.mk false m s e).supported80 .nearestTiesToEven).value := rfl

theorem supported80_spec (mode : RoundingMode) :
    let out := l.supported80 mode
    out.value.raw.canonical? = some out.value.raw ∧
      Std.RoundSpec .x87Extended .afterRounding mode l.neg l.magnitude out.value.raw.datum out.flags :=
  l.extended_spec mode

/-- Connect the total signed path to the checked view used by `extended_error`. -/
theorem supported80_ofRaw? (mode : RoundingMode) :
    Supported80.ofRaw? (l.extended mode).value = some (l.supported80 mode).value :=
  (Supported80.ofRaw?_eq_some_iff _ _).mpr rfl

variable {f : Std.BinFormat} {mode : RoundingMode} {d : Std.Datum} {fl : Flags}

/-- Apply to any of the three specifications above. Rational observation alone
would erase the sign of zero. -/
theorem radixTwo_zero (hs : Std.RoundSpec f .afterRounding mode l.neg l.magnitude d fl)
    (hm : l.m = 0) : d = .fin l.neg 0 ∧ fl = {} := by
  simp only [magnitude, hm, Nat.cast_zero, zero_mul] at hs
  exact hs.unique (Std.roundSpec_zero _ _ _ _)

/-- Nearest-even overflow delivers signed infinity. Directed delivery can saturate. -/
theorem radixTwo_overflow (hs : Std.RoundSpec f .afterRounding mode l.neg l.magnitude d fl) :
    (fl.overflow = true ↔ f.maxFinite < f.grid.roundMagQ mode l.neg l.magnitude) ∧
      (fl.overflow = true → d = Std.overflowResult f mode l.neg ∧ fl.inexact = true) :=
  Proofs.Numeric.Approx.Literal.Legacy.overflow l hs

theorem radixTwo_nearest_inf_iff
    (hs : Std.RoundSpec f .afterRounding .nearestTiesToEven l.neg l.magnitude d fl) :
    d = .inf l.neg ↔ fl.overflow = true :=
  Proofs.Numeric.Approx.Literal.Legacy.nearest_inf_iff l hs

end Silmaril.Numeric.Approx.Literal
