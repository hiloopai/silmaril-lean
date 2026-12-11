module

public import Silmaril.Numeric.Ieee754.Decimal.Defs
import Silmaril.Proofs.Numeric.Ieee754.Decimal.Arithmetic
import Silmaril.Proofs.Numeric.Ieee754.Decimal.Integral
import Silmaril.Numeric.Ieee754.DecimalLattice

/-! # Rounding at a fixed quantum and exact exponent shifts -/

public section

namespace Silmaril.Proofs.Numeric.Ieee754.Decimal

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Decimal

variable {F : DecimalFormat}

private theorem int_pick (mode : RoundingMode) (neg : Bool) (t : ℚ) :
    (Std.roundIntMag mode neg t : ℚ) = Std.pick mode neg (⌊t⌋₊ % 2 = 0) t ⌊t⌋₊ ⌈t⌉₊ := by
  have ends : Std.pick mode neg (⌊t⌋₊ % 2 = 0) t (⌊t⌋₊ : ℚ) (⌈t⌉₊ : ℚ) = ⌊t⌋₊ ∨
      Std.pick mode neg (⌊t⌋₊ % 2 = 0) t (⌊t⌋₊ : ℚ) (⌈t⌉₊ : ℚ) = ⌈t⌉₊ :=
    Std.pickBy_cases _ _ _ _ _ _ _
  unfold Std.roundIntMag
  split <;> simp_all

theorem quantize_spec (mode : RoundingMode) (x y : Decimal F) (p : Policy) :
    QuantizeSpec mode p.nan x y (quantizeWith mode x y p) := by
  cases x <;> cases y <;> simp only [QuantizeSpec, quantizeWith]
  · rename_i b n hn a m hm
    let k := Std.roundIntMag mode b (n.value / power m.exponent)
    have ok : F.Fits ⟨k, m.exponent⟩ ↔ (k : ℚ) < F.limit := by
      simp [DecimalFormat.Fits, DecimalFormat.Admits, hm.1.2, hm.2]
    rw [← int_pick]
    by_cases h : (k : ℚ) < F.limit
    · rw [ite_eq_left h, dite_eq_left (ok.mpr h)]
      exact ⟨rfl, by simp [sameQuantum], rfl⟩
    · rw [ite_eq_right h, dite_eq_right (mt ok.mp h)]
      exact deliver_spec _ _ _ _ _
  all_goals exact deliver_spec _ _ _ _ _

theorem quantize_same (mode : RoundingMode) (b a : Bool) (n m : Number)
    (hn : F.Fits n) (hm : F.Fits m) (eq : n.exponent = m.exponent) (p : Policy) :
    quantizeWith mode (.finite b n hn) (.finite a m hm) p = .pure (.finite b n hn) := by
  have same : n.value / power m.exponent = n.coefficient := by
    rw [Number.value, eq, mul_div_cancel_right₀ _ (power_positive _).ne']
  have ident : (⟨Std.roundIntMag mode b (n.value / power m.exponent), m.exponent⟩ : Number) =
      n := by
    rw [same, ← eq]
    simp [Std.roundIntMag]
  simp [quantizeWith, ident, hn, Result.pure, Flags.empty]

theorem scaleB_fits (mode : RoundingMode) (b : Bool) (n : Number) (hn : F.Fits n)
    (k : Int) (hk : F.Fits ⟨n.coefficient, n.exponent + k⟩) (p : Policy) :
    scaleBWith mode (.finite b n hn) k p = .pure (.finite b ⟨n.coefficient, n.exponent + k⟩ hk) := by
  let m : Number := ⟨n.coefficient, n.exponent + k⟩
  have eq : n.value * power k = m.value := by simp [Number.value, m, power_add, mul_assoc]
  unfold scaleBWith exactScaleB
  simp only [datum, exponent, eq]
  let out := deliver mode p.nan [.finite b n hn] m.exponent (.num b m.value)
  obtain ⟨hd, hq, hf⟩ := deliver_fits mode p.nan [.finite b n hn] b m hk
  change out = .pure (.finite b m hk)
  change out.value.datum = _ at hd
  change out.value.exponent = _ at hq
  change out.flags = _ at hf
  obtain ⟨v, flags⟩ := out
  cases v <;> simp only [datum, exponent] at hd hq
  · rename_i a l hl
    obtain ⟨sign, hv⟩ := Std.Datum.fin.inj hd
    have hc : l.coefficient = m.coefficient := by
      rw [Number.value, Number.value, hq] at hv
      exact_mod_cast mul_right_cancel₀ (power_positive _).ne' hv
    have same : l = m := by cases l; simp_all [m]
    simp only [same, sign, Result.pure]
    exact congrArg (Result.mk _) hf
  all_goals cases hd

theorem quantize_flags (mode : RoundingMode) (x y : Decimal F) (p : Policy) :
    let f := (quantizeWith mode x y p).flags
    f.overflow = false ∧ f.underflow = false ∧ f.divisionByZero = false := by
  cases x <;> cases y <;> simp only [quantizeWith] <;>
    (try split) <;> exact ⟨rfl, rfl, rfl⟩

end Silmaril.Proofs.Numeric.Ieee754.Decimal
