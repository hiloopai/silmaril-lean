module

import Silmaril.Numeric.Unum.TypeIII.Thms

/-! Kernel-checked examples of the 2022 format. Hex literals name entire words. -/

open Silmaril.Numeric Silmaril.Numeric.Unum.TypeIII

private def p8 (w : BitVec 8) : Posit 8 := ⟨w, by decide⟩

private def rational {n : Nat} (p : Posit n) : Option ℚ := p.decode.map Dyadic.toRat

example : Posit.ofNat? 1 0 = none ∧ Posit.ofNat? 8 256 = none := by decide +kernel
example : Posit.ofNat? 8 128 = some (Posit.nar (by decide)) := by decide +kernel

-- All four encodings of the smallest precision.
example : ([0, 1, 2, 3] : List (BitVec 2)).map (fun w => rational ⟨w, by decide⟩) =
    [some 0, some 1, none, some (-1)] := by decide +kernel

-- One remaining exponent bit gives 10₂, never 01₂.
example : (p8 0x03).fields.exponent = 2 ∧ rational (p8 0x03) = some (1 / 262144) := by
  decide +kernel

-- The same magnitude uses different fields on opposite sides of zero.
example : (p8 0x4d).fields.regime = 0 ∧ (p8 0x4d).fields.exponent = 1 ∧
    (p8 0x4d).fields.fraction = 5 / 8 ∧ rational (p8 0x4d) = some (13 / 4) := by decide +kernel

example : (p8 0xb3).fields.regime = -1 ∧ (p8 0xb3).fields.exponent = 2 ∧
    (p8 0xb3).fields.fraction = 3 / 8 ∧ rational (p8 0xb3) = some (-13 / 4) := by decide +kernel

example : rational (p8 0x01) = some (1 / 16777216) ∧ rational (p8 0x7f) = some 16777216 ∧
    rational (p8 0x81) = some (-16777216) ∧ rational (p8 0xff) = some (-1 / 16777216) := by
  decide +kernel

example : ((p8 0x7f).widen 8).bits = 0x7f00 ∧
    rational ((p8 0x7f).widen 8) = some 16777216 := by decide +kernel

example : (p8 0x40).fields.fractionBits = 3 ∧ (p8 0x70).fields.fractionBits = 1 ∧
    (p8 0x7f).fields.fractionBits = 0 := by decide +kernel

example : rational (⟨0x40000001, by decide⟩ : Posit 32) = some (134217729 / 134217728) := by
  decide +kernel

-- Shared observations carry exact values and exclude NaR from ordered comparison.
example : Approx.toGeneralExact (κ := ℚ) (p8 0xb3) =
    .num (Approx.Extended.finite (-13 / 4)) := by decide +kernel

example (p : Posit 16) :
    Approx.toValue (Approx.toGeneralExact (κ := Exact.Decimal) p) = Approx.point p (Approx.isPoint p) := by
  rw [Approx.point_eq_toValue, Approx.GeneralExactView.coherent]

example : (p8 0x80).nativeCompare (p8 0x81) = .lt ∧
    (p8 0x80).nativeCompare (p8 0x80) = .eq := by decide +kernel

example {n : Nat} (h : 2 ≤ n) :
    ¬ Approx.OrderedEq (Posit.nar h) (Posit.nar h) ∧
      ¬ Approx.OrderedLT (Posit.nar h) (Posit.zero h) := by
  simp [Posit.orderedEq_iff, Posit.orderedLT_iff]

example {n : Nat} (h : 2 ≤ n) : Approx.enclose (Posit.nar h) = {.nan} := by
  rw [Posit.enclose_eq, Posit.decode_nar]; rfl

/-! ## One rounding from exact rationals (§4.1) -/

private def r4 : ℚ → Posit 4 := Posit.roundRat (by decide)

-- The lower and upper values are 1 and 4. Appending 1 supplies the
-- missing low exponent bit. The decision value is 2, below the midpoint.
example : Posit.valueAt 4 false 4 = 1 ∧ Posit.valueAt 4 false 5 = 4 ∧
    Posit.threshold 4 false 4 = 2 := by decide +kernel

-- Here §4.1 chooses the farther endpoint. A half-distance bound would fail.
example : (r4 (9 / 4)).toRat? = some 4 ∧ |(4 : ℚ) - 9 / 4| > (4 - 1) / 2 ∧
    Posit.errorBound 4 (9 / 4) = 2 := by decide +kernel

-- Rounding first to five bits would turn this same input into a four-bit tie.
example : (Posit.roundRat (n := 5) (by decide) (9 / 4)).toRat? = some 2 ∧
    (r4 2).toRat? = some 1 := by decide +kernel

-- Odd lower word at a tie, and a boundary with neither exponent bit explicit.
example : (r4 8).toRat? = some 16 ∧ (r4 (-8)).toRat? = some (-16) ∧
    Posit.threshold 4 false 6 = 64 ∧ (r4 64).toRat? = some 16 ∧
    (r4 80).toRat? = some 256 := by decide +kernel

-- Zero stays zero. Nonzero underflow and overflow saturate on both sides.
example : (r4 0).bits.toNat = 0 ∧ (r4 (1 / 257)).bits.toNat = 1 ∧
    (r4 (-1 / 257)).bits.toNat = 15 ∧ (r4 257).bits.toNat = 7 ∧
    (r4 (-257)).bits.toNat = 9 := by decide +kernel

example : (Posit.roundRat (n := 2) (by decide) (-1 / 7)).toRat? = some (-1) := by decide +kernel

example : Posit.ofRat? (n := 8) (by decide) (-13 / 4) = some (p8 0xb3) ∧
    Posit.ofRat? (n := 4) (by decide) (1 / 3) = none ∧
    Posit.ofRat? (n := 4) (by decide) (9 / 4) = none := by decide +kernel

-- Signed scientific tokens and a tie inside a full fraction field.
example : (2.25 : Posit 4).toRat? = some 4 ∧ (-2.25 : Posit 4).toRat? = some (-4) ∧
    (-1.0625 : Posit 8).toRat? = some (-1) := by decide +kernel

example : (-0.0 : Posit 8).bits.toNat = 0 ∧ (1e3 : Posit 4).toRat? = some 256 := by decide +kernel

example {n : Nat} (h : 2 ≤ n) (p : Posit n) (x : ℚ) (hx : p.toRat? = some x) :
    Posit.ofRat? h x = some p ∧ Posit.roundRat h x = p :=
  ⟨(Posit.ofRat?_eq_some_iff h x p).2 hx, Posit.roundRat_toRat? h hx⟩
