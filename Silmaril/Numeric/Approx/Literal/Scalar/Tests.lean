module

import Silmaril.Numeric.Approx.Literal.Scalar.Thms
import Silmaril.Numeric.Unum.TypeII.Thms

/-! # Signed rounding and literal enclosure regressions -/

open Silmaril.Numeric Silmaril.Numeric.Approx Silmaril.Numeric.Ieee754

private def tenth : Literal := ⟨true, 1, true, 1⟩

example : (tenth.binary .binary16 .nearestTiesToEven).value = (-0.1 : Binary16) :=
  (tenth.binary_notation _).symm

example : (tenth.ball? (-0.1 : Binary16)).map Ball.radius = some (1 / 40960) := by decide +kernel

-- Negating an upward-rounded positive operand gives the wrong signed direction.
example : (tenth.binary .binary16 .towardPositive).value ≠
    -((Literal.mk false 1 true 1).binary .binary16 .towardPositive).value := by decide +kernel

example (l : Literal) (h : l.magnitude ≤ Std.Interchange.binary32.fmt.maxFinite) :
    ∃ b, l.ball? (Binary32.equivF32 (l.binary .binary32 .nearestTiesToEven).value) = some b ∧
      l.Contains b ∧ b.radius ≤ Precision.errorBound Std.Interchange.binary32.fmt l.magnitude :=
  l.ball?_of_map (Literal.binary_error .binary32) Binary32.equivF32 Formats.f32_value h

example (l : Literal) (h : l.magnitude ≤ Std.Interchange.binary64.fmt.maxFinite) :
    ∃ b, l.ball? (Binary64.equivF64 (l.binary .binary64 .nearestTiesToEven).value) = some b ∧
      l.Contains b ∧ b.radius ≤ Precision.errorBound Std.Interchange.binary64.fmt l.magnitude :=
  l.ball?_of_map (Literal.binary_error .binary64) Binary64.equivF64 Formats.f64_value h

example (l : Literal) (h : l.magnitude ≤ Std.BinFormat.x87Extended.maxFinite) :
    ∃ b, (Formats.Supported80.ofRaw? (l.extended .nearestTiesToEven).value).bind l.ball? = some b ∧
      l.Contains b ∧ b.radius ≤ Precision.errorBound .x87Extended l.magnitude :=
  l.ball?_of_contract Literal.extended_error h

-- Half a subnormal decimal quantum rounds to signed zero. The radius remains positive.
private def tiny : Literal := ⟨true, 5, true, 102⟩

example : (tiny.decimal .decimal32 .nearestTiesToEven).value.datum = .fin true 0 := by
  decide +kernel

example : (tiny.ball? (-5e-102 : Decimal32)).map Ball.radius = some (5e-102 : ℚ) := by
  decide +kernel

example (l : Literal) (F : DecimalFormat) (h : l.magnitude ≤ F.maxFinite.value) :
    ∃ b, l.ball? (l.notationValue : Decimal F) = some b ∧ l.Contains b ∧
      b.radius ≤ Decimal.power (Decimal.qexp F l.magnitude) / 2 := by
  rw [l.decimal_notation F]
  exact l.ball?_of_contract (Literal.decimal_error .nearestTiesToEven F) h

-- A finite saturated center can still support a ball. Infinity cannot.
private def large : Literal := ⟨false, 7, false, 4⟩

example : (large.ball? (large.binary .binary16 .nearestTiesToEven).value).isNone := by
  decide +kernel
example : (large.binary .binary16 .towardZero).flags.overflow ∧
    (large.ball? (large.binary .binary16 .towardZero).value).map Ball.radius = some 4496 := by
  decide +kernel

-- An outward-rounded radius can underflow upward to the least subnormal.
example : ((tiny.binaryBall? .binary16 (0 : ℚ)).map fun b => b.contains tiny.value) = some true :=
  by decide +kernel
example : (large.binaryBall? .binary16 (0 : ℚ)).isNone := by decide +kernel

-- The positive endpoint is excluded. Rounding the signed negative input succeeds.
example : (1.0 : Option (FixedPoint.Number .q1_15)) = none := by decide +kernel
example : ((Literal.mk true 10 true 1).fixed? .q1_15 .nearestTiesToEven).map
    FixedPoint.Number.toRat = some (-1) := by decide +kernel

-- The Type II environment determines the unique cell. Membership does not imply a point.
example (l : Literal) {n : Nat} (E : Unum.TypeII.Env ℚ n) (w : Unum.TypeII.Word n) :
    l.Contains (E.decode w) ↔ E.encode l.value = w :=
  E.encode_spec l.value w

-- On-grid inputs produce radius zero in every direction.
example (l : Literal) (F : Std.Interchange) (mode : RoundingMode)
    (hx : Representable (Binary F) (Value.finite l.value)) :
    let c := (l.binary F mode).value
    l.ball? c = some ⟨c, 0⟩ := by
  have hv : toValue (l.binary F mode).value = Value.finite l.value :=
    congrArg toValue (l.binary_exact mode hx).1
  exact (l.ball?_eq_some_iff _ _).mpr ⟨l.value, hv, by simp⟩

example (s t : Bool) (e : Nat) (F : DecimalFormat) :
    ((Literal.mk s 0 t e).notationValue : Decimal F).datum = .fin s 0 := by
  rw [Literal.decimal_notation]
  exact (Decimal.ofScientificWith_zero .nearestTiesToEven s t e).1

example (l : Literal) (F : FixedPoint.Format) (mode : RoundingMode) (G : Std.Interchange)
    (lo : F.storage.minValue ≤ F.roundedRaw mode l.value)
    (hi : F.roundedRaw mode l.value ≤ F.storage.maxValue)
    (hr : Literal.radiusBound mode F.step ≤ G.fmt.maxFinite) :
    ∃ c b, l.fixed? F mode = some c ∧ l.binaryBall? G c = some b ∧ l.Contains b :=
  l.binaryBall?_of_contract (Literal.fixed?_error mode F) ⟨lo, hi⟩ hr
