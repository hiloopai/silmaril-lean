module

public import Silmaril.Numeric.Expansion.Defs
public import Silmaril.Numeric.Ieee754.Precision.Defs
import Silmaril.Numeric.Ieee754.Precision.Thms
import Mathlib.Tactic.Linarith

/-! A priori error for the low-to-high fold, including an absolute underflow allowance. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion

open Silmaril.Numeric.Expansion
open Silmaril.Numeric.Ieee754

variable {α : Type} {o : Ops α} {xs : List α} {u tiny : ℚ}

private theorem mass_nonneg (o : Ops α) (xs : List α) : 0 ≤ mass o xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact add_nonneg (abs_nonneg _) ih

private theorem estimateFrom_bound (s : SumExact o) (hu : 0 ≤ u) (e : SumBound o u tiny)
    {a q : α} {r : ℚ} (h : estimateFrom? o a xs = some (q, r)) :
    r ≤ ((1 + u) ^ xs.length - 1) * (|o.val a| + mass o xs + tiny) := by
  induction xs generalizing a q r with
  | nil => cases h; simp
  | cons x xs ih =>
    obtain ⟨p, hp, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨t, v⟩, hs, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    let M := |o.val a| + mass o (x :: xs) + tiny
    have hm : |o.val a + o.val x| + tiny ≤ M := by
      dsimp [M, mass]
      linarith only [abs_add_le (o.val a) (o.val x), mass_nonneg o xs]
    have hl := (e _ _ _ hp).trans (mul_le_mul_of_nonneg_left hm hu)
    have hh : |o.val p.hi| + mass o xs + tiny ≤ (1 + u) * M := by
      have ht : o.val p.hi = (o.val a + o.val x) - o.val p.lo := by
        linarith only [s _ _ _ hp]
      rw [ht]
      dsimp [M, mass] at hl ⊢
      linarith only [hl, abs_sub (o.val a + o.val x) (o.val p.lo), abs_add_le (o.val a) (o.val x)]
    have hc : 0 ≤ (1 + u) ^ xs.length - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    calc
      _ ≤ u * M + ((1 + u) ^ xs.length - 1) * ((1 + u) * M) :=
        add_le_add hl ((ih hs).trans (mul_le_mul_of_nonneg_left hh hc))
      _ = ((1 + u) ^ (x :: xs).length - 1) * M := by rw [List.length_cons, pow_succ]; ring

theorem estimate_bound (s : SumExact o) (hu : 0 ≤ u) (e : SumBound o u tiny)
    {q : α} {r : ℚ} (h : estimate? o xs = some (q, r)) :
    r ≤ ((1 + u) ^ (xs.length - 1) - 1) * (mass o xs + tiny) := by
  cases xs with
  | nil => cases h; simp
  | cons x xs => exact estimateFrom_bound s hu e h

theorem nearest_sumBound (s : SumExact o) (f : Std.BinFormat)
    (rn : ∀ x y p, o.twoSum x y = some p →
      let t := o.val x + o.val y
      o.val p.hi = Std.signed (decide (t < 0)) (Precision.nearest f (decide (t < 0)) |t|)) :
    SumBound o (2 ^ (-(f.prec : ℤ))) (2 ^ f.emin) := by
  intro x y p hp
  let t := o.val x + o.val y
  let neg := decide (t < 0)
  have hs : Std.signed neg |t| = t := by
    by_cases hn : t < 0
    · simp [Std.signed, neg, hn, abs_of_neg hn]
    · simp [Std.signed, neg, hn, abs_of_nonneg (le_of_not_gt hn)]
  have he : |o.val p.lo| = abs (Precision.nearest f neg |t| - |t|) := by
    have ht : o.val p.lo = t - o.val p.hi := by dsimp [t]; linarith only [s _ _ _ hp]
    rw [ht, abs_sub_comm, rn _ _ _ hp]
    exact (congrArg (fun v => |Std.signed neg (Precision.nearest f neg |t|) - v|) hs.symm).trans
      (Precision.signed_error neg _ _)
  rw [he, mul_add]
  have hr := f.grid.roundMagQ_spec f.one_le_prec .nearestTiesToEven neg (abs_nonneg t)
  rcases le_or_gt (2 ^ f.emin) |t| with hn | ht
  · refine (Precision.normal_error hn hr).trans ?_
    rw [mul_comm |t|]
    exact le_add_of_nonneg_right (by positivity)
  · refine (Precision.subnormal_error (abs_nonneg _) ht hr).trans ?_
    rw [sub_eq_add_neg, zpow_add₀ (by decide : (2 : ℚ) ≠ 0), mul_comm (2 ^ f.emin)]
    exact le_add_of_nonneg_left (by positivity)

end Silmaril.Proofs.Numeric.Expansion
