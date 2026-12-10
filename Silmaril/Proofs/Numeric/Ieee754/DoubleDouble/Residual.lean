module

public import Silmaril.Numeric.Ieee754.Std.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rounding error of a sum lies on the finer operand lattice. -/

public section

namespace Silmaril.Proofs.Numeric.Ieee754.DoubleDouble

open Silmaril.Numeric.Ieee754.Std

def Multiple (e : ℤ) (x : ℚ) : Prop := ∃ k : ℤ, x = k * (2 : ℚ) ^ e

private theorem multiple_of_le {e f : ℤ} (h : e ≤ f) (n : ℕ) :
    Multiple e (n * (2 : ℚ) ^ f) := by
  refine ⟨n * 2 ^ (f - e).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  congr 2
  omega

theorem Multiple.neg {e : ℤ} {x : ℚ} (h : Multiple e x) : Multiple e (-x) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨-k, by simp⟩

private theorem multiple_abs {e : ℤ} {x : ℚ} : Multiple e |x| ↔ Multiple e x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    exact ⟨fun hn => by simpa using hn.neg, Multiple.neg⟩

theorem Multiple.add {e : ℤ} {x y : ℚ} (hx : Multiple e x) (hy : Multiple e y) :
    Multiple e (x + y) := by
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨l, rfl⟩ := hy
  exact ⟨k + l, by simp [add_mul]⟩

theorem Multiple.rep {e : ℤ} {x : ℚ} {g : Grid} (h : Multiple e x)
    (he : g.Admits e) (hp : 1 ≤ g.prec) (hx : |x| ≤ (2 : ℚ) ^ g.prec * 2 ^ e) :
    g.Rep |x| := by
  obtain ⟨k, rfl⟩ := h
  have hepos : 0 < (2 : ℚ) ^ e := by positivity
  have habs : |(k : ℚ)| = k.natAbs := by simp
  rw [abs_mul, abs_of_pos hepos, habs] at hx ⊢
  have hk := le_of_mul_le_mul_right hx hepos
  exact g.rep_mul hp (by exact_mod_cast hk) he

theorem Multiple.of_rep {g : Grid} {e : ℤ} (he : g.lo = some e) {x : ℚ} (hx : g.Rep |x|) :
    Multiple e x := by
  obtain ⟨n, f, _, hf, h⟩ := hx
  apply multiple_abs.mp
  rw [h]
  exact multiple_of_le (hf e (by simp [he])) n

private theorem ordered_residual {g : Grid} (hp : 1 ≤ g.prec) {a b r : ℚ}
    {m n : ℕ} {e f : ℤ} (hab : e ≤ f)
    (hm : m < 2 ^ g.prec) (he : g.Admits e) (ha : |a| = m * (2 : ℚ) ^ e)
    (hb : |b| = n * (2 : ℚ) ^ f) (hb' : g.Rep |b|) (hr : g.Rep r)
    (near : ∀ c : ℚ, g.Rep c → abs (|a + b| - r) ≤ abs (|a + b| - c)) :
    g.Rep (abs (|a + b| - r)) := by
  have ma : Multiple e |a| := ha ▸ multiple_of_le le_rfl m
  have mb : Multiple e |b| := hb ▸ multiple_of_le hab n
  have ms := (multiple_abs.mp ma).add (multiple_abs.mp mb)
  let t := (2 : ℚ) ^ g.prec * 2 ^ e
  by_cases hs : |a + b| ≤ t
  · have hz := near _ (ms.rep he hp hs)
    rw [sub_self, abs_zero] at hz
    rw [le_antisymm hz (abs_nonneg _)]
    exact g.rep_zero
  -- Above t, even the lower rounding neighbor is at least t.
  have ht : g.Rep t := by
    simpa [t] using (g.rep_mul (K := ℚ) hp (k := 2 ^ g.prec) le_rfl he)
  have htr : t ≤ r := by
    have h := near _ ht
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hs))] at h
    linarith [le_abs_self (|a + b| - r)]
  obtain ⟨k, q, hk, _, hq⟩ := hr
  have heq : e ≤ q := by
    by_contra! h
    have hk' : (k : ℚ) < 2 ^ g.prec := by exact_mod_cast hk
    have hu : r < t := calc
      r = k * (2 : ℚ) ^ q := hq
      _ < 2 ^ g.prec * (2 : ℚ) ^ q := mul_lt_mul_of_pos_right hk' (by positivity)
      _ ≤ t := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) h.le) (by positivity)
    exact (not_lt_of_ge htr) hu
  have mr : Multiple e r := hq ▸ multiple_of_le heq k
  have md : Multiple e (|a + b| - r) := by
    rw [sub_eq_add_neg]
    exact (multiple_abs.mpr ms).add mr.neg
  apply md.rep he hp
  calc
    _ ≤ abs (|a + b| - |b|) := near _ hb'
    _ ≤ |(a + b) - b| := abs_abs_sub_abs_le_abs_sub _ _
    _ = (m : ℚ) * 2 ^ e := by rw [add_sub_cancel_right, ha]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hm.le) (by positivity)

theorem residual_rep {g : Grid} (hp : 1 ≤ g.prec) {a b r : ℚ}
    (ha : g.Rep |a|) (hb : g.Rep |b|) (hr : g.Rep r)
    (near : ∀ c : ℚ, g.Rep c → abs (|a + b| - r) ≤ abs (|a + b| - c)) :
    g.Rep (abs (|a + b| - r)) := by
  obtain ⟨m, e, hm, he, hma⟩ := ha
  obtain ⟨n, f, hn, hf, hnb⟩ := hb
  rcases le_total e f with h | h
  · exact ordered_residual hp h hm he hma hnb ⟨n, f, hn, hf, hnb⟩ hr near
  · rw [add_comm a b] at near ⊢
    exact ordered_residual hp h hn hf hnb hma ⟨m, e, hm, he, hma⟩ hr near

end Silmaril.Proofs.Numeric.Ieee754.DoubleDouble
