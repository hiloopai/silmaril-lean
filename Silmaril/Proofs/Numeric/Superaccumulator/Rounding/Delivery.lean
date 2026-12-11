module

public import Silmaril.Numeric.Superaccumulator.Rounding.Defs
import Silmaril.Numeric.Superaccumulator.Thms
import Silmaril.Numeric.Ieee754.Std.CoreBridge
import Silmaril.Proofs.Numeric.Superaccumulator.Rounding.Magnitude

/-! Packing, exception flags and the signed superaccumulator observation. -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Rounding

open Silmaril.Numeric
open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std
open Silmaril.Numeric.Superaccumulator (State Kind Summary)
open Silmaril.Numeric.Superaccumulator.Rounding

private theorem largest_value (F : Interchange) : (largest F).value = F.fmt.maxFinite := by
  have h : 1 ≤ 2 ^ F.fmt.prec := Nat.one_le_pow _ _ (by decide)
  simp [largest, Magnitude.value, BinFormat.maxFinite, Nat.cast_sub h]

theorem finiteFields_eq (F : Interchange) (neg : Bool) (r : Magnitude) :
    finiteFields F neg r = F.encode (.fin neg r.value) := by
  unfold finiteFields Interchange.encode
  by_cases h : r.coeff = 0
  · simp [h, (value_zero r).mpr h]
  · simp only [h, mt (value_zero r).mp h, ↓reduceIte, ← target_eq _ r h, floor_eq]

private theorem overflowFields_eq (F : Interchange) (mode : RoundingMode) (neg : Bool) :
    overflowFields F mode neg = F.encode (overflowResult F.fmt mode neg) := by
  simp only [overflowFields, finiteFields_eq, largest_value]
  cases mode <;> cases neg <;> rfl

theorem tinyAfter_eq (F : Interchange) (mode : RoundingMode) (neg : Bool) (x : Magnitude)
    (hx : x.coeff ≠ 0) :
    tinyAfter F mode neg x (roundAt mode neg x (target F.fmt.grid x)).1 =
      decide (F.fmt.gridUnbounded.roundMagQ mode neg x.value < 2 ^ F.fmt.emin) := by
  have he : (roundAt mode neg x (target F.fmt.grid x)).1.exp = target F.fmt.grid x := rfl
  unfold tinyAfter
  simp only [he]
  by_cases h : target F.fmt.grid x = target F.fmt.gridUnbounded x <;>
    simp only [h, ↓reduceIte, less_eq, roundAt_eq _ _ _ _ hx] <;> simp [Magnitude.value] <;> rfl

theorem numeric_eq (F : Interchange) (mode : RoundingMode) (neg : Bool) (x : Magnitude) :
    numeric F mode neg x = Binary.deliver F mode (.num neg x.value) := by
  simp only [Binary.deliver, deliverQ, abs_of_nonneg (value_nonneg x), roundQ, numeric]
  by_cases h : x.coeff = 0
  · simp [h, (value_zero x).mpr h, CoreBridge.roundMagQ_zero, Interchange.encode,
      not_lt.mpr F.fmt.maxFinite_pos.le]
  · have hn := mt (value_zero x).mp h
    simp only [h, ↓reduceIte, less_eq, largest_value, tinyAfter_eq _ _ _ _ h, lost_eq,
      roundAt_eq _ _ _ _ h, finiteFields_eq, overflowFields_eq]
    by_cases ho : F.fmt.maxFinite < F.fmt.grid.roundMagQ mode neg x.value <;>
      simp [ho, hn, Tiny, Bool.and_comm]

variable {F : Interchange} {k : Kind}

private theorem quantum_eq (F : Interchange) (k : Kind) :
    Superaccumulator.quantum F k = 2 ^ baseExp F k := by
  cases k
  · rfl
  · exact Superaccumulator.quantum_dot F

private theorem signed_outcome (a : State F k) (z : Bool) :
    ofSigned a.value z = .num (if a.total = 0 then z else decide (a.total < 0))
      (Magnitude.mk a.total.natAbs (baseExp F k)).value := by
  have hp : (0 : ℚ) < 2 ^ baseExp F k := by positivity
  have ha : (a.total.natAbs : ℚ) = |(a.total : ℚ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  simp only [State.value, quantum_eq, ofSigned, Magnitude.value, ha]
  by_cases hz : a.total = 0
  · simp [hz]
  · simp [hz, hp.ne', abs_mul, abs_of_pos hp, mul_neg_iff, hp, not_lt_of_ge hp.le]

private theorem special_outcome (s : Summary) (mode : RoundingMode) (v : ℚ)
    (h : s.invalid || s.nan || s.posInf || s.negInf) : s.outcome mode 0 = s.outcome mode v := by
  unfold Summary.outcome
  split <;> simp_all
  split <;> simp_all

theorem finish_eq (a : State F k) (mode : RoundingMode) :
    finish a mode = a.finish mode := by
  simp only [finish, State.finish, State.outcome]
  split
  next h => rw [special_outcome _ _ a.value h]
  next h =>
    simp at h
    simp [Summary.outcome, h, signed_outcome, numeric_eq]

end Silmaril.Proofs.Numeric.Superaccumulator.Rounding
