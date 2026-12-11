module

public import Silmaril.Numeric.Interval.Arithmetic.Defs
public import Silmaril.Numeric.Interval.Thms

public section

namespace Silmaril.Proofs.Numeric.Interval.Arithmetic

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Interval
open Silmaril.Numeric.Approx

variable {F : Std.Interchange}

private theorem signed_spec (mode : RoundingMode) (q : ℚ) (zero : Bool) :
    let r := Binary.deliver F mode (Std.ofSigned q zero)
    ∃ s m, Std.signed s m = q ∧ Std.RoundSpec F.fmt .afterRounding mode s m r.value.datum r.flags := by
  by_cases h : q = 0
  · subst q
    simp only [Std.ofSigned, ↓reduceIte]
    exact ⟨zero, 0, by simp [Std.signed], Binary.deliver_num_spec mode zero le_rfl⟩
  simp only [Std.ofSigned, h, ↓reduceIte]
  refine ⟨decide (q < 0), |q|, ?_, Binary.deliver_num_spec mode _ (abs_nonneg _)⟩
  by_cases hn : q < 0
  · simp [Std.signed, hn, abs_of_neg hn]
  · simp [Std.signed, hn, abs_of_nonneg (le_of_not_gt hn)]

private theorem add_mem_cc {l u v w : Binary F} {a b c d : ℚ} {x y : ℝ}
    (hi : finiteBounds? l u = some (a, b)) (hj : finiteBounds? v w = some (c, d))
    (hx : (a : ℝ) ≤ x ∧ x ≤ (b : ℝ)) (hy : (c : ℝ) ≤ y ∧ y ≤ (d : ℝ)) :
    (cc (Binary.addWith .towardNegative l v).value
        (Binary.addWith .towardPositive u w).value).Contains (x + y) := by
  unfold finiteBounds? at hi hj
  split at hi <;> try contradiction
  rename_i s m t n hl hu
  split at hj <;> try contradiction
  rename_i p k q j hv hw
  cases hi
  cases hj
  simp only [Binary.addWith, hl, hu, hv, hw]
  obtain ⟨_, _, he, hs⟩ := signed_spec (F := F) .towardNegative
    (Std.signed s m + Std.signed p k) (Std.sumZeroSign .towardNegative s p)
  obtain ⟨_, _, he', hs'⟩ := signed_spec (F := F) .towardPositive
    (Std.signed t n + Std.signed q j) (Std.sumZeroSign .towardPositive t q)
  refine ⟨lower_le hs ?_, le_upper hs' ?_⟩
  · rw [he, Rat.cast_add]
    exact EReal.coe_le_coe (add_le_add hx.1 hy.1)
  · rw [he', Rat.cast_add]
    exact EReal.coe_le_coe (add_le_add hx.2 hy.2)

/-- A linear function takes its extrema at endpoints, in either order. -/
private theorem scale_bounds {a b x : ℝ} (hx : a ≤ x ∧ x ≤ b) (t : ℝ) :
    min (t * a) (t * b) ≤ t * x ∧ t * x ≤ max (t * a) (t * b) := by
  rcases le_total 0 t with h | h
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hx.1 h),
      (mul_le_mul_of_nonneg_left hx.2 h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hx.2 h),
      (mul_le_mul_of_nonpos_left hx.1 h).trans (le_max_left _ _)⟩

private theorem product_mem {a b c d : ℚ} {x y : ℝ}
    (hx : (a : ℝ) ≤ x ∧ x ≤ (b : ℝ)) (hy : (c : ℝ) ≤ y ∧ y ≤ (d : ℝ)) :
    (product F a b c d).Contains (x * y) := by
  have h := scale_bounds hx y
  simp only [mul_comm y] at h
  have ha := scale_bounds hy a
  have hb := scale_bounds hy b
  apply ofRat_mem <;> push_cast
  · exact (min_le_min ha.1 hb.1).trans h.1
  · exact h.2.trans (max_le_max ha.2 hb.2)

private theorem inv_decreasing {a b : ℝ} (hab : a ≤ b) (h : 0 < a ∨ b < 0) : b⁻¹ ≤ a⁻¹ := by
  rcases h with h | h
  · exact inv_anti₀ h hab
  · simpa using inv_anti₀ (neg_pos.mpr h) (neg_le_neg hab)

theorem binary_mem_ext {op : Op} {i j : Interval F} {x y : EReal}
    (hx : i.ContainsExt x) (hy : j.ContainsExt y) (hd : op.Defined x y) :
    (binary op i j).ContainsExt (op.ext x y) := by
  have hi := normalize_mem.mpr hx
  have hj := normalize_mem.mpr hy
  unfold binary onFinite₂
  cases ei : i.normalize <;> rw [ei] at hi
  case invalid | empty => exact hi.elim
  cases ej : j.normalize <;> rw [ej] at hj
  case invalid | empty => exact hj.elim
  rename_i l u v w
  dsimp only
  cases ei' : finiteBounds? l u
  · exact entire_mem _ _
  cases ej' : finiteBounds? v w
  · exact entire_mem _ _
  rename_i ab cd
  obtain ⟨a, b⟩ := ab
  obtain ⟨c, d⟩ := cd
  obtain ⟨x, rfl, hx'⟩ := finiteBounds_ext ei' hi
  obtain ⟨y, rfl, hy'⟩ := finiteBounds_ext ej' hj
  cases op
  · exact add_mem_cc ei' ej' hx' hy'
  · change (ofRat F (a - d) (b - c)).Contains (x - y)
    apply ofRat_mem <;> push_cast
    · exact sub_le_sub hx'.1 hy'.2
    · exact sub_le_sub hx'.2 hy'.1
  · exact product_mem hx' hy'
  · change (if c ≤ 0 ∧ 0 ≤ d then entire F else product F a b d⁻¹ c⁻¹).Contains (x / y)
    split
    · exact entire_mem _ _
    rename_i h
    have hs : 0 < (c : ℝ) ∨ (d : ℝ) < 0 := by
      rcases not_and_or.mp h with h | h
      · exact .inl (Rat.cast_pos.mpr (lt_of_not_ge h))
      · right; exact_mod_cast lt_of_not_ge h
    rw [div_eq_mul_inv]
    apply product_mem hx'
    push_cast
    exact ⟨inv_decreasing hy'.2 (hs.imp_left fun h => h.trans_le hy'.1),
      inv_decreasing hy'.1 (hs.imp_right fun h => hy'.2.trans_lt h)⟩

end Silmaril.Proofs.Numeric.Interval.Arithmetic
