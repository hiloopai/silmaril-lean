module

public import Silmaril.Numeric.Expansion.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

/-! Propagation of a lower bit boundary through grow and domination by the last word. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion

open Silmaril.Numeric.Expansion

variable {α : Type} {o : Ops α} {b : Bands α} {xs ys zs : List α} {a : α}

theorem normal_cons :
    Normal o b (a :: xs) ↔
      o.val a ≠ 0 ∧ (∀ x ∈ xs, b.high a ≤ b.low x) ∧ Normal o b xs := by
  simp only [Normal, List.forall_mem_cons, List.pairwise_cons]
  tauto

theorem emit_normal (o : Ops α) (b : Bands α) (a : α) :
    Normal o b (emit o a []) := by
  unfold emit
  split <;> simp_all [Normal]

private theorem inherits_floor {x y z : α} {k : ℤ} (h : Inherits o b x y z)
    (hx : o.val x ≠ 0 → k ≤ b.low x) (hy : o.val y ≠ 0 → k ≤ b.low y) :
    o.val z ≠ 0 → k ≤ b.low z := by
  intro hz
  rcases h with h | ⟨hn, hl⟩ | ⟨hn, hl⟩
  · exact (hz h).elim
  · exact (hx hn).trans hl
  · exact (hy hn).trans hl

/-- The key to grow: a bound on the low bits of the remaining inputs
also bounds those of every later output, even through cancellation. -/
private theorem grow_floor (s : SumSeparated o b) {k : ℤ}
    (ha : o.val a ≠ 0 → k ≤ b.low a) (hx : ∀ x ∈ xs, k ≤ b.low x)
    (h : grow? o xs a = some zs) : ∀ z ∈ zs, k ≤ b.low z := by
  induction xs generalizing a zs with
  | nil =>
    cases h
    unfold emit
    split <;> simp_all
  | cons x xs ih =>
    obtain ⟨p, hp, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hs, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    obtain ⟨hhi, hlo, _⟩ := s _ _ _ hp
    obtain ⟨hhead, htail⟩ := List.forall_mem_cons.mp hx
    have hr := ih (inherits_floor hhi ha (fun _ => hhead)) htail hs
    unfold emit
    split
    · exact hr
    · rename_i hn
      exact List.forall_mem_cons.mpr ⟨inherits_floor hlo ha (fun _ => hhead) hn, hr⟩

theorem grow_normal (s : SumSeparated o b) (hn : Normal o b xs)
    (h : grow? o xs a = some zs) : Normal o b zs := by
  induction xs generalizing a zs with
  | nil => cases h; exact emit_normal o b a
  | cons x xs ih =>
    obtain ⟨p, hp, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hs, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    obtain ⟨_, hbelow, htail⟩ := normal_cons.mp hn
    have hr := ih htail hs
    unfold emit
    split
    · exact hr
    · rename_i hl
      obtain ⟨_, hh, hx⟩ := (s _ _ _ hp).2.2 hl
      exact normal_cons.mpr ⟨hl,
        grow_floor s (fun _ => hh) (fun y hy => hx.trans (hbelow y hy)) hs, hr⟩

theorem sum_normal (s : SumSeparated o b) (hn : Normal o b xs)
    (h : sum? o xs ys = some zs) : Normal o b zs := by
  induction ys generalizing xs with
  | nil => cases h; exact hn
  | cons y ys ih =>
    obtain ⟨ts, ht, hz⟩ := Option.bind_eq_some_iff.mp h
    exact ih (grow_normal s hn ht) hz

theorem scale_normal (s : SumSeparated o b) (h : scale? o xs a = some zs) :
    Normal o b zs := by
  obtain ⟨ts, _, hz⟩ := Option.bind_eq_some_iff.mp h
  exact sum_normal s (by simp [Normal]) hz

theorem product_normal (s : SumSeparated o b) (h : product? o xs ys = some zs) :
    Normal o b zs := by
  induction ys generalizing zs with
  | nil => cases h; simp [Normal]
  | cons y ys ih =>
    obtain ⟨row, _, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hs, hz⟩ := Option.bind_eq_some_iff.mp ht
    exact sum_normal s (ih hs) hz

theorem compress_normal (s : SumSeparated o b) (h : compress? o xs = some zs) :
    Normal o b zs := by
  cases xs with
  | nil => cases h; simp [Normal]
  | cons x xs =>
    obtain ⟨⟨q, ts⟩, _, hz⟩ := Option.bind_eq_some_iff.mp h
    exact sum_normal s (emit_normal o b q) hz

theorem fitsAt_scaled (n k : ℤ) (w : ℕ) (hn : |n| < 2 ^ w) :
    FitsAt ((n : ℚ) * 2 ^ k) k (k + w) := by
  intro hz
  have hp := zpow_pos (by decide : (0 : ℚ) < 2) k
  have hnz : n ≠ 0 := by intro h; simp [h] at hz
  have hmin : (1 : ℚ) ≤ |(n : ℚ)| := by
    have ht : (1 : ℤ) ≤ |n| := abs_pos.mpr hnz
    exact_mod_cast ht
  have hmax : |(n : ℚ)| + 1 ≤ (2 : ℚ) ^ w := by
    have ht : |n| + 1 ≤ 2 ^ w := hn
    exact_mod_cast ht
  rw [mul_div_cancel_right₀ _ hp.ne', abs_mul, abs_of_pos hp,
    zpow_add₀ (by decide : (2 : ℚ) ≠ 0), zpow_natCast]
  refine ⟨by simp, ?_, ?_⟩
  · simpa using mul_le_mul_of_nonneg_right hmin hp.le
  · simpa [add_mul, mul_comm] using mul_le_mul_of_nonneg_right hmax hp.le

private theorem pow_mono {i j : ℤ} (h : i ≤ j) : (2 : ℚ) ^ i ≤ 2 ^ j :=
  zpow_le_zpow_right₀ (by decide) h

theorem normal_order (f : Fits o b) (hn : Normal o b xs) :
    xs.Pairwise (fun x y => |o.val x| < |o.val y|) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hb, ht⟩ := normal_cons.mp hn
    refine List.pairwise_cons.mpr ⟨?_, ih ht⟩
    intro y hy
    have hpos := zpow_pos (by decide : (0 : ℚ) < 2) (b.low x)
    linarith only [hpos, (f x hx).2.2, pow_mono (hb y hy), (f y (ht.1 y hy)).2.1]

private theorem leading_mem (o : Ops α) (a : α) (xs : List α) :
    leading o (a :: xs) ∈ a :: xs := by
  rw [leading, List.getLastD_cons]
  exact List.getLastD_mem_cons

/-- The first quantum pays for strictness at the upper endpoint.
All the intervening intervals telescope, even for mixed signs. -/
private theorem leading_padded (f : Fits o b) (hn : Normal o b (a :: xs)) :
    |value o (a :: xs) - o.val (leading o (a :: xs))| + 2 ^ b.low a ≤
      2 ^ b.low (leading o (a :: xs)) := by
  induction xs generalizing a with
  | nil => simp [value, leading]
  | cons x xs ih =>
    obtain ⟨ha, hb, ht⟩ := normal_cons.mp hn
    have he : leading o (a :: x :: xs) = leading o (x :: xs) := by
      simp only [leading, List.getLastD_cons]
    rw [he, value, add_sub_assoc]
    have htri := abs_add_le (o.val a) (value o (x :: xs) - o.val (leading o (x :: xs)))
    linarith only [htri, ih ht, (f a ha).2.2, pow_mono (hb x (by simp))]

theorem leading_error (f : Fits o b) (hn : Normal o b xs) (hne : xs ≠ []) :
    |value o xs - o.val (leading o xs)| < 2 ^ b.low (leading o xs) := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have hpos := zpow_pos (by decide : (0 : ℚ) < 2) (b.low x)
    linarith only [leading_padded f hn, hpos]

theorem leading_sign (f : Fits o b) (z : o.val o.zero = 0) (hn : Normal o b xs) :
    (value o xs < 0 ↔ o.val (leading o xs) < 0) ∧
    (0 < value o xs ↔ 0 < o.val (leading o xs)) ∧
    (value o xs = 0 ↔ xs = []) := by
  cases xs with
  | nil => simp [value, leading, z]
  | cons x xs =>
    have hnz := hn.1 _ (leading_mem o x xs)
    have he := (leading_error f hn (by simp)).trans_le (f _ hnz).2.1
    rcases lt_or_gt_of_ne hnz with h | h
    · rw [abs_of_neg h, abs_lt] at he
      have hv : value o (x :: xs) < 0 := by linarith only [he.2]
      simp [hv, h, not_lt.mpr hv.le, not_lt.mpr h.le, hv.ne]
    · rw [abs_of_pos h, abs_lt] at he
      have hv : 0 < value o (x :: xs) := by linarith only [he.1]
      simp [hv, h, not_lt.mpr hv.le, not_lt.mpr h.le, hv.ne']

end Silmaril.Proofs.Numeric.Expansion
