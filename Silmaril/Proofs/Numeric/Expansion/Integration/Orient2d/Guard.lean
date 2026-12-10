module

public import Silmaril.Numeric.Expansion.Integration.Orient2d.Defs
import Silmaril.Numeric.Expansion.Thms
import Mathlib.Tactic.Linarith

/-! The first occupied quantum bounds the magnitude even when the signs alternate. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Orient2d

open Silmaril.Numeric.Ieee754
open Silmaril.Numeric.Expansion
open Silmaril.Numeric.Expansion.Orient2d

variable {F : Std.Interchange} {α : Type} {k : Backend F α}
variable {o : Ops α} {b : Bands α} {xs : List α} {ts : Terms α} {a : α}

private theorem pos (i : ℤ) : 0 < (2 : ℚ) ^ i := zpow_pos (by decide) i

private theorem mono {i j : ℤ} (h : i ≤ j) : (2 : ℚ) ^ i ≤ 2 ^ j :=
  zpow_le_zpow_right₀ (by decide) h

theorem quantum_le (f : Fits o b) (hn : Normal o b (a :: xs)) :
    2 ^ b.low a ≤ |value o (a :: xs)| := by
  induction xs generalizing a with
  | nil => simpa [value] using (f a (hn.1 a (by simp))).2.1
  | cons x xs ih =>
    obtain ⟨ha, hb, ht⟩ := normal_cons.mp hn
    have htri := abs_sub (value o (a :: x :: xs)) (o.val a)
    have he : value o (a :: x :: xs) - o.val a = value o (x :: xs) := by
      rw [value, add_sub_cancel_left]
    rw [he] at htri
    linarith only [htri, ih ht, (f a ha).2.2, mono (hb x (by simp))]

private theorem small_bound (f : Fits k.ops k.bands) {x y : α}
    (h : Small k (a :: xs) (x, y)) :
    |k.ops.val x * k.ops.val y| ≤ (2 : ℚ) ^ (k.bands.low a - 3) := by
  by_cases hx : k.ops.val x = 0
  · simpa [hx] using (pos (k.bands.low a - 3)).le
  by_cases hy : k.ops.val y = 0
  · simpa [hy] using (pos (k.bands.low a - 3)).le
  have bound (z : α) (hz : k.ops.val z ≠ 0) : |k.ops.val z| ≤ 2 ^ k.bands.high z := by
    linarith only [(f z hz).2.2, pos (k.bands.low z)]
  rw [abs_mul]
  refine (mul_le_mul (bound x hx) (bound y hy) (abs_nonneg _) (pos _).le).trans ?_
  rw [← zpow_add₀ (by decide : (2 : ℚ) ≠ 0)]
  exact mono ((h.resolve_left hx).resolve_left hy)

private theorem total_bound (f : Fits k.ops k.bands) (h : Safe k (a :: xs) ts) :
    |total k.ops ts| ≤ (ts.length : ℚ) * 2 ^ (k.bands.low a - 3) := by
  induction ts with
  | nil => simp [total]
  | cons t ts ih =>
    obtain ⟨x, y⟩ := t
    obtain ⟨hh, ht⟩ := List.forall_mem_cons.mp h
    rw [total, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm
      ((ts.length : ℚ) * _)]
    exact (abs_add_le _ _).trans (add_le_add (small_bound f hh) (ih ht))

private theorem empty_total (h : Safe k [] ts) : total k.ops ts = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨x, y⟩ := t
    obtain ⟨hh, ht⟩ := List.forall_mem_cons.mp h
    rcases hh with hx | hy | hf
    · simp [total, hx, ih ht]
    · simp [total, hy, ih ht]
    · exact hf.elim

theorem safe_error (f : Fits k.ops k.bands) (hn : Normal k.ops k.bands xs)
    (h : Safe k xs ts) (hl : ts.length < 8) :
    total k.ops ts = 0 ∨ |total k.ops ts| < |value k.ops xs| := by
  cases xs with
  | nil => exact .inl (empty_total h)
  | cons a xs =>
    right
    have he : (8 : ℚ) * 2 ^ (k.bands.low a - 3) = 2 ^ k.bands.low a := by
      rw [show (8 : ℚ) = 2 ^ (3 : ℤ) by decide +kernel,
        ← zpow_add₀ (by decide : (2 : ℚ) ≠ 0), add_sub_cancel]
    have hl' : (ts.length : ℚ) < 8 := by exact_mod_cast hl
    calc
      _ ≤ _ := total_bound f h
      _ < 8 * 2 ^ (k.bands.low a - 3) := mul_lt_mul_of_pos_right hl' (pos _)
      _ = _ := he
      _ ≤ _ := quantum_le f hn

theorem safe_sign (f : Fits k.ops k.bands) (z : k.ops.val k.ops.zero = 0)
    (hn : Normal k.ops k.bands xs) (h : Safe k xs ts) (hl : ts.length < 8) :
    sign (k.ops.val (leading k.ops xs)) = sign (value k.ops xs + total k.ops ts) := by
  obtain ⟨hneg, hpos, _⟩ := leading_sign f z hn
  have he : sign (k.ops.val (leading k.ops xs)) = sign (value k.ops xs) := by
    simp only [sign, hneg, hpos]
  rw [he]
  rcases safe_error f hn h hl with hz | herr
  · rw [hz, add_zero]
  rcases lt_or_ge (value k.ops xs) 0 with hv | hv
  · rw [abs_of_neg hv, abs_lt] at herr
    have hs : value k.ops xs + total k.ops ts < 0 := by linarith only [herr.2]
    simp [sign, hv, hs]
  · rw [abs_of_nonneg hv, abs_lt] at herr
    have hs : 0 < value k.ops xs + total k.ops ts := by linarith only [herr.1]
    have hp : 0 < value k.ops xs := by linarith only [herr.1, herr.2]
    simp [sign, hp, hs, not_lt.mpr hv, not_lt.mpr hs.le]

end Silmaril.Proofs.Numeric.Expansion.Orient2d
