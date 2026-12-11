module

public import Silmaril.Logic.Lem.Library.Numbers.Thms

/-! # Fixed points of word negation and changes of signed range -/

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Conversions.Proofs

theorem abs_eq {w} (x : BitVec w) :
    (if decide (0 ≤ x.toInt) then x else -x) = x.abs := by
  rw [BitVec.abs_eq, BitVec.msb_eq_toInt]
  simp only [decide_eq_true_eq, show x.toInt < 0 ↔ ¬0 ≤ x.toInt by omega, ite_not]

theorem abs_exact_iff {w : Nat} (hp : 0 < w) (x : BitVec w) :
    x.abs.toInt = (x.toInt.natAbs : Int) ↔ x ≠ BitVec.intMin w := by
  rw [BitVec.toInt_abs_eq_natAbs, BitVec.toInt_intMin_of_pos hp]
  have : (0 : Int) < 2 ^ (w - 1) := Int.pow_pos (by decide)
  split <;> simp_all; omega

/-- Absolute value commutes with strict widening except at the
    negative end of the smaller signed interval. -/
theorem abs_wide_iff {w v : Nat} (hp : 0 < w) (hv : w < v) (x : BitVec w) :
    (x.signExtend v).abs = x.abs.signExtend v ↔ x ≠ BitVec.intMin w := by
  have h : x.signExtend v ≠ BitVec.intMin v := by
    intro e
    have ee := congrArg BitVec.toInt e
    rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_intMin_of_pos (by omega)] at ee
    have := BitVec.le_toInt x
    have lt : (2 : Int) ^ (w - 1) < 2 ^ (v - 1) := Int.pow_lt_pow_of_lt (by decide) (by omega)
    omega
  rw [← BitVec.toInt_inj, (abs_exact_iff (by omega) _).mpr h, BitVec.toInt_signExtend_of_le (by omega),
      BitVec.toInt_signExtend_of_le (by omega), eq_comm, abs_exact_iff hp]

theorem abs_value {w} (x : BitVec w) : x.abs = BitVec.ofNat w x.toInt.natAbs := by
  rw [← abs_eq, ← BitVec.ofInt_natCast]
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h
  · rw [Int.ofNat_natAbs_of_nonneg h, BitVec.ofInt_toInt]
  · rw [show (x.toInt.natAbs : Int) = -x.toInt by omega, BitVec.ofInt_neg, BitVec.ofInt_toInt]

private theorem neg_self {w} (y : BitVec w) : -y = y ↔ y = 0 ∨ y = BitVec.intMin w := by
  by_cases h : y = BitVec.intMin w
  · simp [h]
  simp only [h, or_false, ← BitVec.toInt_inj, BitVec.toInt_neg_of_ne_intMin h]
  have : (0 : BitVec w).toInt = 0 := by simp
  omega

theorem abs_narrow_iff {w v : Nat} (hw : w ≤ v) (x : BitVec v) :
    let y := x.signExtend w
    y.abs = x.abs.signExtend w ↔ x.msb = y.msb ∨ y = 0 ∨ y = BitVec.intMin w := by
  dsimp only
  rw [← neg_self]
  cases h : x.msb <;> cases k : (x.signExtend w).msb <;>
    simp [BitVec.abs_eq, h, k, BitVec.signExtend_neg_of_le hw, eq_comm]

end Silmaril.Logic.Lem.Library.Numbers.Conversions.Proofs
