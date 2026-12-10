module

public import Silmaril.Numeric.Unum.TypeIII.Defs
import Silmaril.Numeric.Exact.Thms
import Silmaril.Proofs.Numeric.Unum.TypeIII.Fields

/-! Factor the scaled integer into the significand and scale in §3.3. -/

public section

namespace Silmaril.Proofs.Numeric.Unum.TypeIII

open Silmaril.Numeric.Unum.TypeIII

theorem fraction_bounds (f : Fields) : 0 ≤ f.fraction ∧ f.fraction < 1 := by
  have h : f.numerator < 2 ^ f.fractionBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hd : (0 : ℚ) < 2 ^ f.fractionBits := pow_pos (by decide) _
  exact ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (div_lt_one hd).2 (by exact_mod_cast h)⟩

theorem value_eq (f : Fields) (s : Bool) :
    (f.value s).toRat =
      ((if s then -2 else 1) + f.fraction) * (2 : ℚ) ^ f.scale s := by
  have hd : (2 : ℚ) ^ f.fractionBits ≠ 0 := pow_ne_zero _ (by decide)
  simp only [Fields.value, Silmaril.Numeric.Exact.Dyadic.toRat_ofScaled, Fields.fraction,
    Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
    zpow_sub₀ (by decide : (2 : ℚ) ≠ 0), zpow_natCast]
  rw [← mul_div_assoc, mul_div_right_comm, add_div, mul_div_cancel_right₀ _ hd]
  cases s <;> simp

theorem value_pos (f : Fields) : 0 < (f.value false).toRat := by
  rw [value_eq]
  exact mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (fraction_bounds f).1)
    (zpow_pos (by decide) _)

theorem value_neg (f : Fields) : (f.value true).toRat < 0 := by
  rw [value_eq]
  have := (fraction_bounds f).2
  exact mul_neg_of_neg_of_pos (by simp; grind) (zpow_pos (by decide) _)

private theorem scale_gap {a b : Int} (h : a < b) :
    (2 : ℚ) ^ a * 2 ≤ 2 ^ b := by
  rw [← zpow_add_one₀ (by decide)]
  exact zpow_le_zpow_right₀ (by decide) (by omega)

/-- The two signs use different half-open significand ranges. For negative
words a larger unsigned scale gives a smaller power of two. -/
private theorem value_lt_of_scale_lt (s : Bool) (f g : Fields)
    (h : f.scale false < g.scale false) : (f.value s).toRat < (g.value s).toRat := by
  rw [value_eq, value_eq]
  have hf := (fraction_bounds f).2
  have hg := (fraction_bounds g).1
  have pf : (0 : ℚ) < 2 ^ f.scale s := zpow_pos (by decide) _
  have pg : (0 : ℚ) < 2 ^ g.scale s := zpow_pos (by decide) _
  cases s
  · have gap := scale_gap h
    have hi := mul_lt_mul_of_pos_right (show 1 + f.fraction < 2 by grind) pf
    have lo := mul_le_mul_of_nonneg_right (show 1 ≤ 1 + g.fraction by grind) pg.le
    simp only [Bool.false_eq_true, ↓reduceIte]
    grind
  · have gap := scale_gap (show g.scale true < f.scale true by
      change -(g.scale false + 1) < -(f.scale false + 1); omega)
    have hi := mul_lt_mul_of_pos_right (show -2 + f.fraction < -1 by grind) pf
    have lo := mul_le_mul_of_nonneg_right (show -2 ≤ -2 + g.fraction by grind) pg.le
    simp only [↓reduceIte]
    grind

theorem value_order (s : Bool) (b u v : Nat) (hlt : u < v) (hv : v < 2 ^ (b + 1)) :
    ((Fields.read b u).value s).toRat < ((Fields.read b v).value s).toRat := by
  rcases scale_order b u v hlt hv with h | ⟨he, hm, hf⟩
  · exact value_lt_of_scale_lt s _ _ h
  · have hs : (Fields.read b u).scale s = (Fields.read b v).scale s := by
      cases s
      · exact he
      · exact congrArg (fun t : Int => -(t + 1)) he
    rw [value_eq, value_eq, hs]
    apply mul_lt_mul_of_pos_right _ (zpow_pos (by decide) _)
    apply add_lt_add_right
    unfold Fields.fraction
    rw [hm]
    exact div_lt_div_of_pos_right (by exact_mod_cast hf) (pow_pos (by decide) _)

end Silmaril.Proofs.Numeric.Unum.TypeIII
