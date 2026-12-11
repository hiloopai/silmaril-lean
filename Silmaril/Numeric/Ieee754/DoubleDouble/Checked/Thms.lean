module

public import Silmaril.Numeric.Ieee754.DoubleDouble.Checked.Defs
public import Silmaril.Numeric.Ieee754.DoubleDouble.Thms
import Silmaril.Proofs.Numeric.Ieee754.DoubleDouble.Checked.Reference

/-!
# Guarantees of checked double-double arithmetic

The conversion bound is `max (2⁻¹⁰⁶ |q|) 2⁻¹⁰⁷⁵`, including for tiny
residuals. Subtraction inherits the stronger addition bound. Products and
quotients can fall between lattice points even when every operand is exact.
-/

public section

namespace Silmaril.Numeric.Ieee754.DoubleDouble.Checked

/-- Both initial rounds and the final high round must be finite. The last
residual is then exact by the normalization theorem. -/
theorem ofRat_succeeds_iff (q : ℚ) :
    (∃ z, (ofRat q).value = some z) ↔ ∃ h l k,
      value? (rn q) = some h ∧ value? (rn (q - h)) = some l ∧ value? (rn (h + l)) = some k :=
  Proofs.Numeric.Ieee754.DoubleDouble.Checked.ofRat_succeeds_iff q

/-- All inputs through the largest finite binary64 magnitude are accepted. -/
theorem ofRat_in_range {q : ℚ} (hq : |q| ≤ Std.Interchange.binary64.fmt.maxFinite) :
    ∃ z, (ofRat q).value = some z :=
  Proofs.Numeric.Ieee754.DoubleDouble.Checked.ofRat_in_range hq

theorem ofRat_rejected {q : ℚ} (h : (ofRat q).value = none) :
    (ofRat q).flags = { overflow := true, inexact := true } := by
  change (split? q).bind normalize? = none at h
  simp only [ofRat, h, Option.bind_none]

theorem ofRat_spec {q : ℚ} {z : DoubleDouble} (hz : (ofRat q).value = some z) :
    Approximates q z (ofRat q).flags :=
  Proofs.Numeric.Ieee754.DoubleDouble.Checked.ofRat_spec hz

/-- Conversion loses no information if a pair represents the input and conversion succeeds. -/
theorem ofRat_exact {x z : DoubleDouble} {q : ℚ}
    (hx : x.toRat? = some q) (hz : (ofRat q).value = some z) :
    z.Normalized ∧ z.toRat? = some q ∧ (ofRat q).flags = Flags.empty :=
  Proofs.Numeric.Ieee754.DoubleDouble.Checked.ofRat_exact hx hz

/-- Even if a negative input rounds to zero, both output words encode positive zero. -/
theorem ofRat_zero_result {q : ℚ} {z : DoubleDouble}
    (hz : (ofRat q).value = some z) (hv : z.toRat? = some 0) : z = ⟨0, 0⟩ :=
  Proofs.Numeric.Ieee754.DoubleDouble.Checked.ofRat_zero_result hz hv

theorem ofScientific_eq (m e : Int) :
    ofScientific m e = ofRat ((m : ℚ) * (10 : ℚ) ^ e) := rfl

/-- Lean's scientific syntax uses an unsigned mantissa and a signed exponent. -/
theorem literal_eq (m : Nat) (s : Bool) (e : Nat) :
    ofRat (OfScientific.ofScientific m s e : ℚ) =
      ofScientific m (if s then -(e : ℤ) else e) := by
  rw [Rat.ofScientific_def', ofScientific_eq, Int.cast_natCast]

theorem ofScientific_spec {m e : Int} {z : DoubleDouble}
    (hz : (ofScientific m e).value = some z) :
    Approximates ((m : ℚ) * (10 : ℚ) ^ e) z (ofScientific m e).flags :=
  ofRat_spec hz

variable {x y z : DoubleDouble} {a b : ℚ}

theorem neg_invalid (hx : x.toRat? = none) : neg x = invalid := by simp [neg, hx]

theorem binary_invalid (f : ℚ → ℚ → Result (Option DoubleDouble))
    (h : x.toRat? = none ∨ y.toRat? = none) : binary f x y = invalid := by
  rcases h with hx | hy
  · simp [binary, hx]
  · cases hx : x.toRat? <;> simp [binary, hx, hy]

theorem neg_eq (hx : x.toRat? = some a) : neg x = ofRat (-a) := by simp [neg, hx]

theorem neg_exact (hx : x.toRat? = some a) (hz : (neg x).value = some z) :
    z.Normalized ∧ z.toRat? = some (-a) ∧ (neg x).flags = Flags.empty :=
  Proofs.Numeric.Ieee754.DoubleDouble.Checked.neg_exact hx hz

/-- Erasing flags recovers the original reference addition, even on rejection. -/
theorem add_value (x y : DoubleDouble) : (add x y).value = add? x y :=
  Proofs.Numeric.Ieee754.DoubleDouble.Checked.add_value x y

theorem add_eq (hx : x.toRat? = some a) (hy : y.toRat? = some b) :
    add x y = ofRat (a + b) := by simp [add, binary, hx, hy]

theorem sub_eq (hx : x.toRat? = some a) (hy : y.toRat? = some b) :
    sub x y = ofRat (a - b) := by simp [sub, binary, hx, hy]

theorem sub_error (hx : x.toRat? = some a) (hy : y.toRat? = some b) (hz : (sub x y).value = some z) :
    ∃ v, z.toRat? = some v ∧ |v - (a - b)| ≤ (2 : ℚ) ^ (-106 : ℤ) * |a - b| :=
  Proofs.Numeric.Ieee754.DoubleDouble.Checked.sub_error hx hy hz

theorem mul_eq (hx : x.toRat? = some a) (hy : y.toRat? = some b) :
    mul x y = ofRat (a * b) := by simp [mul, binary, hx, hy]

theorem mul_spec (hx : x.toRat? = some a) (hy : y.toRat? = some b) (hz : (mul x y).value = some z) :
    Approximates (a * b) z (mul x y).flags := by
  rw [mul_eq hx hy] at hz ⊢
  exact ofRat_spec hz

theorem div_zero (hx : x.toRat? = some a) (hy : y.toRat? = some 0) :
    div x y = if a = 0 then invalid else ⟨none, { divisionByZero := true }⟩ := by
  simp [div, binary, hx, hy]

theorem div_eq (hx : x.toRat? = some a) (hy : y.toRat? = some b) (hb : b ≠ 0) :
    div x y = ofRat (a / b) := by simp [div, binary, hx, hy, hb]

theorem div_spec (hx : x.toRat? = some a) (hy : y.toRat? = some b) (hb : b ≠ 0)
    (hz : (div x y).value = some z) : Approximates (a / b) z (div x y).flags := by
  rw [div_eq hx hy hb] at hz ⊢
  exact ofRat_spec hz

end Silmaril.Numeric.Ieee754.DoubleDouble.Checked
