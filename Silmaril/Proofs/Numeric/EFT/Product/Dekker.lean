module

public import Silmaril.Proofs.Numeric.EFT.Product.Split

/-! Exactness of the four limb products and the ordered correction steps. -/

public section

namespace Silmaril.Proofs.Numeric.EFT.Product

open Silmaril.Numeric.EFT.Product Silmaril.Numeric.Ieee754 DoubleDouble

variable {a b : Binary64} {e d : ℤ} {x y : ℚ}

private theorem mul_bound (hx : |x| ≤ Q e) (hy : |y| ≤ Q d) : |x * y| ≤ Q (e + d) := by
  rw [abs_mul, Qadd]
  exact mul_le_mul hx hy (abs_nonneg _) (Qpos _).le

private theorem add_bound (hx : |x| ≤ Q e) (hy : |y| ≤ Q e) : |x + y| ≤ Q (e + 1) := by
  rw [Qadd, show Q 1 = 2 by norm_num [Q], mul_two]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

private theorem mul_exact (ha : value? a = some x) (hb : value? b = some y)
    (hm : Multiple e (x * y)) (hv : |x * y| ≤ Q d)
    (hl : -1074 ≤ e) (hu : d ≤ 1023) (hw : d ≤ e + 53) :
    value? (a * b) = some (x * y) := by
  obtain ⟨_, h, hr⟩ := mul_round ha hb (range_of_le hv hu)
  rwa [hr.exact (rep hm hl (hv.trans (Qmono hw)))] at h

private theorem sizes (hx : Significand e x) : Q (e + 52) ≤ |x| ∧ |x| ≤ Q (e + 53) := by
  obtain ⟨_, hl, hu⟩ := hx
  rw [Qadd, Qadd]
  norm_num [Q] at hl hu ⊢
  constructor <;> linarith [Qpos e]

theorem twoProd_exact (ha : value? a = some x) (hb : value? b = some y)
    (hx : Significand e x) (hy : Significand d y)
    (he : -1074 ≤ e) (he' : e ≤ 942) (hd : -1074 ≤ d) (hd' : d ≤ 942)
    (hl : -1074 ≤ e + d) (hu : e + d ≤ 917) :
    ∃ p, value? (twoProd a b).hi = some p ∧ value? (twoProd a b).lo = some (x * y - p) ∧
      (twoProd a b).toRat? = some (x * y) ∧ |x * y - p| ≤ Q (e + d + 52) := by
  let t := e + d
  have lb : Q (t + 104) ≤ |x * y| := by
    rw [show t + 104 = (e + 52) + (d + 52) by omega, Qadd, abs_mul]
    exact mul_le_mul (sizes hx).1 (sizes hy).1 (Qpos _).le (abs_nonneg _)
  have ub : |x * y| ≤ Q (t + 106) := by
    rw [show t + 106 = (e + 53) + (d + 53) by omega]
    exact mul_bound (sizes hx).2 (sizes hy).2
  obtain ⟨p, hp, rp⟩ := mul_round ha hb (range_of_le ub (by omega))
  have mp : Multiple (t + 52) p := rp.align (by omega)
    (by rwa [show t + 52 + 52 = t + 104 by omega])
  have ep : |p - x * y| ≤ Q (t + 52) := by
    have h := rp.bound (e := t + 53) (by omega)
      (by rwa [show t + 53 + 53 = t + 106 by omega])
    rwa [show t + 53 - 1 = t + 52 by omega] at h
  obtain ⟨u, v, au, av, ex, mu, bu, mv, bv⟩ := split_exact ha hx he he'
  obtain ⟨w, z, bw, bz, ey, mw, bw', mz, bz'⟩ := split_exact hb hy hd hd'
  have m₁ := multiple_mul mu mw
  have m₂ := multiple_mul mv mw
  have m₃ := multiple_mul mu mz
  have m₄ := multiple_mul mv mz
  have b₁ := mul_bound bu bw'
  have b₂ := mul_bound bv bw'
  have b₃ := mul_bound bu bz'
  have b₄ := mul_bound bv bz'
  have h₁ := mul_exact au bw m₁ b₁ (by omega) (by omega) (by omega)
  have h₂ := mul_exact av bw m₂ b₂ (by omega) (by omega) (by omega)
  have h₃ := mul_exact au bz m₃ b₃ (by omega) (by omega) (by omega)
  have h₄ := mul_exact av bz m₄ b₄ (by omega) (by omega) (by omega)
  -- Bound the errors backwards from the last one, then prove exact delivery forwards.
  let r := p - u * w
  let s := r - v * w
  let k := s - u * z
  have ek : k = (p - x * y) + v * z := by unfold k s r; rw [← ex, ← ey]; ring
  have bk : |k| ≤ Q (t + 53) := by
    rw [ek, show t + 53 = t + 52 + 1 by omega]
    exact add_bound ep (b₄.trans (Qmono (by omega)))
  have bs : |s| ≤ Q (t + 80) := by
    rw [show s = k + u * z by unfold k; ring, show t + 80 = t + 79 + 1 by omega]
    exact add_bound (bk.trans (Qmono (by omega))) (b₃.trans (Qmono (by omega)))
  have br : |r| ≤ Q (t + 81) := by
    rw [show r = s + v * w by unfold s; ring, show t + 81 = t + 80 + 1 by omega]
    exact add_bound bs (b₂.trans (Qmono (by omega)))
  have mr : Multiple (t + 52) r := multiple_sub mp (finer m₁ (by omega))
  have ms : Multiple (t + 27) s := multiple_sub (finer mr (by omega)) (finer m₂ (by omega))
  have mk : Multiple (t + 27) k := multiple_sub ms (finer m₃ (by omega))
  have hr := sub_exact hp h₁ (e := t + 52) (by omega) (by omega) mr (br.trans (Qmono (by omega)))
  have hs := sub_exact hr h₂ (e := t + 27) (by omega) (by omega) ms (bs.trans (Qmono (by omega)))
  have hk := sub_exact hs h₃ (e := t + 27) (by omega) (by omega) mk (bk.trans (Qmono (by omega)))
  have ef : v * z - k = x * y - p := by rw [ek]; ring
  rw [abs_sub_comm] at ep
  have mf : Multiple t (v * z - k) := multiple_sub m₄ (finer mk (by omega))
  have bf : |v * z - k| ≤ Q (t + 53) := by rw [ef]; exact ep.trans (Qmono (by omega))
  have hf := sub_exact h₄ hk hl (by omega) mf bf
  change value? (twoProd a b).lo = some (v * z - k) at hf
  rw [ef] at hf
  change value? (twoProd a b).hi = some p at hp
  exact ⟨p, hp, hf, by simp [toRat?, hp, hf], ep⟩

/-- Decode the implicit leading bit of a normal binary64 word. -/
theorem normal_significand (a : Binary64) (hl : 1 ≤ a.fields.exp) (hu : a.fields.exp < 2047) :
    ∃ x, value? a = some x ∧ Significand ((a.fields.exp : ℤ) - 1075) x := by
  let n := 2 ^ 52 + a.fields.frac
  let e := (a.fields.exp : ℤ) - 1075
  have hn : a.fields.frac < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  have hv : a.datum = .fin a.fields.sign (n * Q e) := by
    unfold Binary.datum Std.Interchange.decode
    rw [ite_eq_right (show a.fields.exp ≠ Std.Interchange.binary64.expMax from (by omega :
      a.fields.exp ≠ 2047)), ite_eq_right (by omega : a.fields.exp ≠ 0)]
    change Std.Datum.fin _ (n * Q ((a.fields.exp : ℤ) - 1 + -1074)) = _
    rw [show (a.fields.exp : ℤ) - 1 + -1074 = e by omega]
  let x := Std.signed a.fields.sign (n * Q e)
  have hx : |x| = n * Q e := abs_signed _ (mul_nonneg (Nat.cast_nonneg _) (Qpos _).le)
  refine ⟨x, by rw [value?, hv], multiple_abs.mp ⟨n, hx⟩, ?_, ?_⟩
  · rw [hx]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ^ 52 ≤ n by omega)) (Qpos e).le
  · rw [hx]
    have h : (n : ℚ) + 1 ≤ 2 ^ 53 := by exact_mod_cast (show n + 1 ≤ 2 ^ 53 by omega)
    exact mul_le_mul_of_nonneg_right (by linarith) (Qpos e).le

theorem twoProd_exact_of_fields (a b : Binary64)
    (ha : 1 ≤ a.fields.exp ∧ a.fields.exp ≤ 2017) (hb : 1 ≤ b.fields.exp ∧ b.fields.exp ≤ 2017)
    (hl : 1076 ≤ a.fields.exp + b.fields.exp) (hu : a.fields.exp + b.fields.exp ≤ 3067) :
    ∃ x y, value? a = some x ∧ value? b = some y ∧ (twoProd a b).toRat? = some (x * y) := by
  obtain ⟨x, va, sx⟩ := normal_significand a ha.1 (by omega)
  obtain ⟨y, vb, sy⟩ := normal_significand b hb.1 (by omega)
  obtain ⟨_, _, _, hp, _⟩ := twoProd_exact va vb sx sy
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨x, y, va, vb, hp⟩

end Silmaril.Proofs.Numeric.EFT.Product
