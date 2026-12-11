module

public import Silmaril.Proofs.Numeric.Expansion.Linear.Scale.Bounds
import Silmaril.Numeric.EFT.Add.Thms
import Mathlib.Tactic.Linarith

/-! Shewchuk's carry bound. Use a Sterbenz difference as a comparison
point for the *inner* rounding, without assuming two rounds are monotone
in the exact product. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Linear.Scale

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion
open Integration.Packed Silmaril.Numeric.Expansion.Linear.Scale
open EFT.Product (Multiple)

variable {x a q : Binary64} {p t : Pair Binary64}

private theorem finer {n : ℕ} {e d : ℤ} (he : e ≤ d) : Multiple e (n * Q d) := by
  refine ⟨n * 2 ^ (d - e).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  congr 2
  omega

/-- Sterbenz on the grid with no upper exponent limit. -/
private theorem difference {c r : ℚ} (hc : fmt.grid.Rep c) (hr : fmt.grid.Rep r)
    (hl : r ≤ c) (hu : c ≤ 2 * r) : fmt.grid.Rep |c - r| := by
  obtain ⟨m, e, hm, he, hv⟩ := hc
  obtain ⟨n, d, hn, hd, hw⟩ := hr
  let k := min e d
  have hk : -1074 ≤ k := le_min (he _ rfl) (hd _ rfl)
  obtain ⟨i, hi⟩ := finer (n := m) (min_le_left e d)
  obtain ⟨j, hj⟩ := finer (n := n) (min_le_right e d)
  have h : Multiple k (c - r) := by
    refine ⟨i - j, ?_⟩
    change c = m * Q e at hv
    change r = n * Q d at hw
    rw [hv, hw, hi, hj, Int.cast_sub, sub_mul]
  apply fits_grid h hk
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  rcases le_total e d with hle | hle
  · rw [show k = e from min_eq_left hle]
    apply le_trans (show c - r ≤ c by linarith)
    rw [hv]
    change m < 2 ^ 53 at hm
    exact mul_le_mul_of_nonneg_right (show (m : ℚ) ≤ 2 ^ (53 : ℕ) by exact_mod_cast hm.le)
      (positive e).le
  · rw [show k = d from min_eq_right hle]
    apply le_trans (show c - r ≤ r by linarith)
    rw [hw]
    change n < 2 ^ 53 at hn
    exact mul_le_mul_of_nonneg_right (show (n : ℚ) ≤ 2 ^ (53 : ℕ) by exact_mod_cast hn.le)
      (positive d).le

private theorem signed_upper {s c : ℚ} (ht : Settled s t) (hc : fmt.grid.Rep |c|) (h : s ≤ c) :
    val t.hi ≤ c := by
  have hh := ht.rounded.nearest hc
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at hh
  linarith [neg_le_abs (s - val t.hi)]

private theorem signed_lower {s c : ℚ} (ht : Settled s t) (hc : fmt.grid.Rep |c|) (h : c ≤ s) :
    c ≤ val t.hi := by
  have hh := ht.rounded.nearest hc
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hh
  linarith [le_abs_self (s - val t.hi)]

theorem endpoints (hx : val x ≠ 0) :
    bands.low x < bands.high x ∧ Q (bands.high x - 1) ≤ |val x| ∧
      |val x| + Q (bands.low x) ≤ Q (bands.high x) := by
  have h := (fits x hx).2.2
  change |val x| + Q (bands.low x) ≤ Q (bands.high x) at h
  refine ⟨?_, ?_, h⟩
  · by_contra! hn
    linarith [mono hn, abs_pos.mpr hx]
  · by_contra! hn
    have := (high_le_iff hx).2 hn
    omega

theorem product_bound (hx : val x ≠ 0) :
    |val x * val a| + Q (bands.low x) * |val a| ≤ Q (bands.high x) * |val a| := by
  rw [abs_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (endpoints hx).2.2 (abs_nonneg _)

theorem product_upper (hx : val x ≠ 0) : |val x * val a| ≤ Q (bands.high x) * |val a| :=
  (le_add_of_nonneg_right (mul_nonneg (positive _).le (abs_nonneg _))).trans (product_bound hx)

/-- Power-of-two components have no product residual. Other components
put at least twice the carry bound in the rounded product head. -/
theorem step_order (hx : val x ≠ 0) (hb : |val q| ≤ Q (bands.low x) * |val a|)
    (hp : Settled (val x * val a) p) (ht : Settled (val q + val p.lo) t) :
    |val t.hi| ≤ |val p.hi| := by
  apply upper ht (grid p.hi)
  apply (abs_add_le _ _).trans
  obtain ⟨hw, hl, hu⟩ := endpoints hx
  by_cases h : bands.high x = bands.low x + 1
  · have hh : |val x| = Q (bands.low x) := by
      rw [h, twice] at hu
      rw [h, add_sub_cancel_right] at hl
      linarith
    have he := fixed hp (by rw [abs_mul, hh]; exact scaled_grid hx hp le_rfl)
    rw [hp.tail, he, sub_self, abs_zero, add_zero, abs_mul, hh]
    exact hb
  · have hh : Q (bands.low x + 1) * |val a| ≤ |val p.hi| := by
      apply lower hp (scaled_grid hx hp (by omega))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((mono (by omega)).trans hl) (abs_nonneg _)
    rw [twice, mul_assoc] at hh
    have hrel := relative hp
    have he := abs_add_le (val p.hi) (val p.lo)
    rw [show val p.hi + val p.lo = val x * val a by rw [hp.tail]; ring] at he
    rw [show Q (-53) = 1 / 9007199254740992 by norm_num [Q]] at hrel
    linarith only [hb, hh, hrel, he, abs_nonneg (val p.lo)]

/-- Exact input to the last round of the step. -/
theorem step_bound (hx : val x ≠ 0) (hb : |val q| ≤ Q (bands.low x) * |val a|)
    (hp : Settled (val x * val a) p) (ht : Settled (val q + val p.lo) t) :
    |val p.hi + val t.hi| ≤ Q (bands.high x) * |val a| := by
  let c := Q (bands.high x) * |val a|
  obtain ⟨hw, hl, _⟩ := endpoints hx
  have hc : fmt.grid.Rep c := scaled_grid hx hp hw.le
  have hu := upper hp hc (product_upper hx)
  have hv : c ≤ 2 * |val p.hi| := by
    have h := lower hp (scaled_grid hx hp (e := bands.high x - 1) (by omega))
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hl (abs_nonneg _))
    unfold c
    rw [show bands.high x = (bands.high x - 1) + 1 by omega, twice, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hd := difference hc (grid p.hi) hu hv
  have ho := step_order hx hb hp ht
  have hq : |val q + val x * val a| ≤ c :=
    (abs_add_le _ _).trans ((add_le_add_left hb _).trans (by
      rw [add_comm]; exact product_bound hx))
  rw [abs_le] at ho hq
  change |val p.hi + val t.hi| ≤ c
  rw [abs_le]
  rcases le_total 0 (val p.hi) with h | h
  · rw [abs_of_nonneg h] at hd ho hu
    have hh := signed_upper ht hd (by rw [hp.tail]; linarith only [hq.2])
    constructor <;> linarith
  · rw [abs_of_nonpos h] at hd ho hu
    have hh := signed_lower ht (c := -(c - -val p.hi)) (by rwa [abs_neg])
      (by rw [hp.tail]; linarith only [hq.1])
    constructor <;> linarith

theorem order_at_zero (hz : val x * val a = 0) (hp : Settled (val x * val a) p)
    (ht : Settled (val q + val p.lo) t) : |val t.hi| ≤ |val p.hi| ↔ val q = 0 := by
  rw [hz] at hp
  have hh := fixed hp (by simpa using fmt.grid.rep_zero (K := ℚ))
  rw [hp.tail, hh, sub_self, add_zero] at ht
  rw [fixed ht (grid q), hh, abs_zero, abs_nonpos_iff]

end Silmaril.Proofs.Numeric.Expansion.Linear.Scale
