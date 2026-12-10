module

public import Silmaril.Numeric.Approx.Spacing.Defs
import Silmaril.Proofs.Numeric.Approx.Spacing.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalize across cohorts, then exclude all finer and coarser lattice points. -/

public section

namespace Silmaril.Proofs.Numeric.Approx.Spacing

open Silmaril.Numeric.Approx.Spacing Silmaril.Numeric.Approx.Formats

variable (g : Radix)

theorem digits_eq : (g.digits : ℤ) = (g.precision : ℤ) - 1 := by
  unfold Radix.digits
  have := g.precision_ge
  omega

theorem digits_succ : g.digits + 1 = g.precision := by
  unfold Radix.digits
  have := g.precision_ge
  omega

theorem base_gt : (1 : ℚ) < g.base := by exact_mod_cast (show 1 < g.base from g.radix_ge)

theorem pos (q : ℤ) : 0 < g.power q := zpow_pos (zero_lt_one.trans (base_gt g)) _

theorem mono {a b : ℤ} (h : a ≤ b) : g.power a ≤ g.power b :=
  zpow_le_zpow_right₀ (base_gt g).le h

theorem scale (n : ℕ) (e : ℤ) : (g.base ^ n : ℕ) * g.power e = g.power (n + e) := by
  unfold Radix.power Floating.quantum Radix.base
  rw [Nat.cast_pow, zpow_add₀ (ne_of_gt (zero_lt_one.trans (base_gt g))), zpow_natCast]

theorem carry (q : ℤ) : (g.limit : ℚ) * g.power q = g.leading * g.power (q + 1) := by
  change (g.base ^ g.precision : ℕ) * g.power q = (g.base ^ g.digits : ℕ) * g.power (q + 1)
  rw [← digits_succ g]
  rw [scale, scale]
  congr 1
  omega

theorem sizes : 1 < g.leading ∧ g.leading + 1 < g.limit := by
  have hd : g.digits ≠ 0 := by have := digits_succ g; have := g.precision_ge; omega
  have h : 1 < g.leading := one_lt_pow₀ g.radix_ge hd
  have he : g.limit = g.leading * g.base := by
    change g.base ^ g.precision = _
    rw [← digits_succ g, pow_succ, Radix.leading]
  have := Nat.mul_le_mul_left g.leading (show 2 ≤ g.base from g.radix_ge)
  omega

theorem range_exp : g.lo ≤ g.hi := by
  unfold Radix.lo Radix.hi Floating.qmin Floating.qmax
  have := g.emin_le
  have := g.emax_ge
  omega

theorem bounds {x : ℚ} (hx : 0 ≤ x) :
    let q := g.exponent x
    g.lo ≤ q ∧ (q = g.lo ∨ g.leading * g.power q ≤ x) ∧ x < g.limit * g.power q := by
  unfold Radix.exponent
  by_cases hz : x = 0
  · simp only [hz, ite_true]
    have := sizes g
    exact ⟨le_rfl, .inl trivial, mul_pos (Nat.cast_pos.mpr (by omega)) (pos g _)⟩
  simp only [ite_eq_right hz]
  let k := Int.log g.base x
  let q := max g.lo (k - g.digits)
  have hl : g.power k ≤ x := Int.zpow_log_le_self g.radix_ge (lt_of_le_of_ne hx (Ne.symm hz))
  have hu : x < g.power (k + 1) := Int.lt_zpow_succ_log_self (show 1 < g.base from g.radix_ge) x
  change g.lo ≤ q ∧ (q = g.lo ∨ _) ∧ _
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · by_cases h : q = g.lo
    · exact .inl h
    right
    change (g.leading : ℚ) * g.power q ≤ x
    rw [Radix.leading, scale, show (g.digits : ℤ) + q = k by unfold q at *; omega]
    exact hl
  · change x < (g.base ^ g.precision : ℕ) * g.power q
    rw [← digits_succ g, scale]
    exact hu.trans_le (mono g (by unfold q; omega))

theorem multiple {x : ℚ} (hx : g.Rep x) (q : ℤ)
    (hl : q = g.lo ∨ g.leading * g.power q ≤ x) :
    ∃ n : ℕ, x = n * g.power q := by
  obtain ⟨m, e, hm, he, rfl⟩ := hx
  have hq : q ≤ e := by
    rcases hl with rfl | hl
    · exact he
    by_contra h
    have a := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hm : (m : ℚ) < g.limit) (pos g e)
    rw [carry] at a
    exact (not_lt_of_ge hl) (a.trans_le (mul_le_mul_of_nonneg_left
      (mono g (by omega)) (Nat.cast_nonneg _)))
  refine ⟨m * g.base ^ (e - q).toNat, ?_⟩
  rw [Nat.cast_mul, mul_assoc, scale, show ((e - q).toNat : ℤ) + q = e by omega]

theorem normalized {x : ℚ} (hx : g.Rep x) (hx0 : 0 ≤ x) :
    let q := g.exponent x
    ∃ n : ℕ, x = n * g.power q ∧ n < g.limit ∧ (q = g.lo ∨ g.leading ≤ n) := by
  obtain ⟨_, hl, hu⟩ := bounds g hx0
  obtain ⟨n, hn⟩ := multiple g hx _ hl
  have hp := pos g (g.exponent x)
  refine ⟨n, hn, Nat.cast_lt.mp (lt_of_mul_lt_mul_right (hn.symm.trans_lt hu) hp.le), ?_⟩
  exact hl.imp_right fun h => Nat.cast_le.mp (le_of_mul_le_mul_right (h.trans_eq hn) hp)

theorem bounded_exp {x : ℚ} (hx : 0 ≤ x) (hm : x ≤ g.maxFinite) : g.exponent x ≤ g.hi := by
  rcases (bounds g hx).2.1 with h | h
  · exact h.le.trans (range_exp g)
  by_contra a
  have hs := sizes g
  have lt : g.maxFinite < (g.limit : ℚ) * g.power g.hi :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (show g.limit - 1 < g.limit by omega)) (pos g _)
  rw [carry] at lt
  exact (not_lt_of_ge hm) ((lt.trans_le (mul_le_mul_of_nonneg_left
    (mono g (show g.hi + 1 ≤ g.exponent x by omega)) (Nat.cast_nonneg _))).trans_le h)

theorem fits {n : ℕ} {q : ℤ} (hn : n < g.limit) (hl : g.lo ≤ q) (hu : q ≤ g.hi) :
    g.Contains (n * g.power q) := by
  rw [Radix.Contains, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pos g _).le)]
  exact ⟨⟨n, q, hn, hl, rfl⟩, mul_le_mul (Nat.cast_le.mpr (show n ≤ g.limit - 1 by omega))
    (mono g hu) (pos g _).le (Nat.cast_nonneg _)⟩

theorem max_rep : g.Rep g.maxFinite :=
  ⟨g.limit - 1, g.hi, by have := sizes g; omega, range_exp g, rfl⟩

/-- Consecutive coefficients, including a carry, on the grid without an upper cutoff. -/
theorem stride {n : ℕ} {q : ℤ} (hn : n < g.limit) (hl : g.lo ≤ q)
    (h : q = g.lo ∨ g.leading ≤ n) :
    Adjacent g.Rep (n * g.power q) ((n + 1 : ℕ) * g.power q) := by
  have hp := pos g q
  refine ⟨⟨n, q, hn, hl, rfl⟩, ?_, mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega)) hp, ?_⟩
  · by_cases a : n + 1 < g.limit
    · exact ⟨n + 1, q, a, hl, rfl⟩
    rw [show n + 1 = g.limit by omega, carry]
    exact ⟨g.leading, q + 1, by have := sizes g; omega, by omega, rfl⟩
  intro z hz
  by_cases a : z ≤ n * g.power q
  · exact .inl a
  have hh := h.imp_right fun k =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k) hp.le).trans (le_of_not_ge a)
  obtain ⟨m, rfl⟩ := multiple g hz q hh
  have nm : n < m := Nat.cast_lt.mp (lt_of_mul_lt_mul_right (lt_of_not_ge a) hp.le)
  exact .inr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr nm) hp.le)

theorem nonneg {x : ℚ} (h : g.Rep x) : 0 ≤ x := by
  obtain ⟨n, q, _, _, rfl⟩ := h
  exact mul_nonneg (Nat.cast_nonneg _) (pos g _).le

theorem restrict_adj {x y : ℚ} (h : Adjacent g.Rep x y) (hy : y ≤ g.maxFinite) :
    Adjacent g.Contains x y := by
  have hx := nonneg g h.1
  refine ⟨?_, ?_, h.2.2.1, ?_⟩
  · rw [Radix.Contains, abs_of_nonneg hx]
    exact ⟨h.1, h.2.2.1.le.trans hy⟩
  · rw [Radix.Contains, abs_of_nonneg (nonneg g h.2.1)]
    exact ⟨h.2.1, hy⟩
  intro z hz
  by_cases a : 0 ≤ z
  · exact h.2.2.2 z (by simpa only [abs_of_nonneg a] using hz.1)
  · exact .inl ((le_of_not_ge a).trans hx)

theorem sym (x : ℚ) (h : g.Contains x) : g.Contains (-x) := by
  simpa only [Radix.Contains, abs_neg] using h

theorem first : Adjacent g.Contains 0 g.minSubnormal := by
  have hs := sizes g
  have h := stride g (n := 0) (by omega) le_rfl (.inl rfl)
  have k := fits g (n := 1) (by omega) le_rfl (range_exp g)
  simpa [Radix.minSubnormal] using restrict_adj g h ((le_abs_self _).trans k.2)

theorem inward {x : ℚ} (hx : g.Rep x) (hm : x ≤ g.maxFinite) :
    let q := g.exponent x
    let back := if g.lo < q ∧ x = g.leading * g.power q then g.power (q - 1) else g.power q
    Adjacent g.Contains (x - back) x := by
  dsimp only
  by_cases hz : x = 0
  · subst x
    simpa [Radix.exponent, Radix.minSubnormal] using reflect_adj (sym g) (first g)
  let q := g.exponent x
  have hl : g.lo ≤ q := (bounds g (nonneg g hx)).1
  obtain ⟨n, he, hn, h⟩ := normalized g hx (nonneg g hx)
  change x = n * g.power q at he
  change q = g.lo ∨ _ at h
  change Adjacent _ (x - if g.lo < q ∧ x = g.leading * g.power q then _ else _) x
  have prev (j : ℕ) (e : ℤ) (hj : j < g.limit) (hle : g.lo ≤ e)
      (hje : e = g.lo ∨ g.leading ≤ j) (hv : x = (j + 1 : ℕ) * g.power e) :
      Adjacent g.Contains (x - g.power e) x := by
    have ha := stride g hj hle hje
    rw [← hv] at ha
    rw [show x - g.power e = j * g.power e by rw [hv, Nat.cast_add, Nat.cast_one]; ring]
    exact restrict_adj g ha hm
  by_cases hb : g.lo < q ∧ x = g.leading * g.power q
  · rw [ite_eq_left hb]
    have hs := sizes g
    apply prev (g.limit - 1) (q - 1) (by omega) (by omega) (.inr (by omega))
    rw [show g.limit - 1 + 1 = g.limit by omega, carry, sub_add_cancel]
    exact hb.2
  rw [ite_eq_right hb]
  have nz : n ≠ 0 := by rintro rfl; simp at he; contradiction
  have hprev : q = g.lo ∨ g.leading ≤ n - 1 := by
    by_contra a
    have eq : n = g.leading := by omega
    exact hb ⟨by omega, eq ▸ he⟩
  exact prev (n - 1) q (by omega) hl hprev (by rwa [show n - 1 + 1 = n by omega])

theorem outward {x : ℚ} (hx : g.Rep x) :
    Adjacent g.Rep x (x + g.power (g.exponent x)) := by
  obtain ⟨n, he, hn, h⟩ := normalized g hx (nonneg g hx)
  have ha := stride g hn (bounds g (nonneg g hx)).1 h
  simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← he] using ha

theorem magnitude_correct {x : ℚ} (hx : g.Rep x) (hm : x ≤ g.maxFinite) :
    (g.magnitude x).Correct g.Contains := by
  have prev := inward g hx hm
  simp only [Sample.Correct, Radix.magnitude]
  refine ⟨prev.2.1, pos g _, prev, ?_⟩
  by_cases h : x < g.maxFinite
  · simp only [ite_eq_left h]
    have ha := outward g hx
    exact restrict_adj g ha ((ha.2.2.2 _ (max_rep g)).resolve_left h.not_ge)
  · simp only [ite_eq_right h]
    exact fun z hz => (le_abs_self z).trans (hz.2.trans (le_of_not_gt h))

theorem sample_correct {x : ℚ} (hx : g.Contains x) : (g.sample x).Correct g.Contains := by
  unfold Radix.sample
  have h := magnitude_correct g hx.1 hx.2
  split
  · rename_i a
    rw [abs_of_neg a] at h
    exact reflect_correct (sym g) h
  · rename_i a
    simpa only [abs_of_nonneg (le_of_not_gt a)] using h

end Silmaril.Proofs.Numeric.Approx.Spacing
