module

public import Silmaril.Numeric.Ieee754.Std.Ops

public section

namespace Silmaril.Proofs.Numeric.Ieee754.Precision

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std

theorem roundQ_exact {f : BinFormat} {x : ℚ} (hr : f.grid.Rep x) (hm : x ≤ f.maxFinite)
    (tin : TininessDetection) (mode : RoundingMode) (neg : Bool) :
    roundQ f tin mode neg x = (.fin neg x, {}) := by
  have h : f.grid.roundMagQ mode neg x = x := by
    apply (f.grid.roundMagQ_eq_iff f.one_le_prec mode neg (Grid.rep_nonneg hr)).2
    exact ⟨x, x, ⟨hr, le_rfl, fun _ _ hc => hc⟩, ⟨hr, le_rfl, fun _ _ hc => hc⟩,
      (pick_self _ _ _ _ _).symm⟩
  simp [roundQ, h, not_lt.mpr hm]

theorem product_rep {a b w : BinFormat} (hp : a.prec + b.prec ≤ w.prec)
    (hq : w.qmin ≤ a.qmin + b.qmin) {x y : ℚ} (hx : a.grid.Rep x) (hy : b.grid.Rep y) :
    w.grid.Rep (x * y) := by
  obtain ⟨m, e, hm, he, rfl⟩ := hx
  obtain ⟨n, d, hn, hd, rfl⟩ := hy
  refine ⟨m * n, e + d, ?_, ?_, ?_⟩
  · calc m * n ≤ m * 2 ^ b.prec := Nat.mul_le_mul_left m hn.le
      _ < 2 ^ a.prec * 2 ^ b.prec := Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _)
      _ ≤ 2 ^ w.prec := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hp
  · simp [Grid.Admits, BinFormat.grid] at he hd ⊢
    exact hq.trans (add_le_add he hd)
  · rw [Nat.cast_mul, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), mul_mul_mul_comm]

theorem mul_via {a b w : BinFormat} (hp : a.prec + b.prec ≤ w.prec)
    (hq : w.qmin ≤ a.qmin + b.qmin) (hm : a.maxFinite * b.maxFinite ≤ w.maxFinite)
    {x y : ℚ} (hx : a.grid.Rep x) (hy : b.grid.Rep y)
    (hxm : x ≤ a.maxFinite) (hym : y ≤ b.maxFinite)
    (s t : Bool) (tin : TininessDetection) (first last : RoundingMode) :
    let e := exactMul (.fin s x) (.fin t y)
    let wide := deliverQ w tin first e
    wide = (.fin (s ^^ t) (x * y), {}) ∧
      deliverQ .binary64 tin last (exactConvert wide.1) = deliverQ .binary64 tin last e := by
  have hr := product_rep hp hq hx hy
  have hb := (mul_le_mul hxm hym (Grid.rep_nonneg hy) ((Grid.rep_nonneg hx).trans hxm)).trans hm
  have he : deliverQ w tin first (exactMul (.fin s x) (.fin t y)) =
      (.fin (s ^^ t) (x * y), {}) := by
    change roundQ w tin first (s ^^ t) |x * y| = _
    rw [abs_of_nonneg (Grid.rep_nonneg hr)]
    exact roundQ_exact hr hb tin first _
  exact ⟨he, by rw [he]; rfl⟩

end Silmaril.Proofs.Numeric.Ieee754.Precision
