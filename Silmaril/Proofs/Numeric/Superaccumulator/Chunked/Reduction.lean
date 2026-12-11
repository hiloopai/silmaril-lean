module

public import Silmaril.Numeric.Superaccumulator.Chunked.Defs
import Silmaril.Proofs.Numeric.Superaccumulator.Chunked.Limbs

/-! Exact overflow conditions and order-independent reductions of bounded grid coefficients. -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Chunked

open Silmaril.Numeric.Superaccumulator.Chunked

variable {w n : Nat}

private theorem prefixes_cons {s a : Int} {xs : List Int} :
    PrefixesFit w n s (a :: xs) ↔ Fits w n s ∧ PrefixesFit w n (s + a) xs := by
  constructor
  · intro h
    refine ⟨by simpa using h [] (by simp), ?_⟩
    intro pre hp
    simpa [Int.add_assoc] using h (a :: pre) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
  · rintro ⟨hs, h⟩ pre hp
    cases pre with
    | nil => simpa using hs
    | cons b pre =>
      obtain ⟨rfl, hpre⟩ := List.cons_prefix_cons.mp hp
      simpa [Int.add_assoc] using h pre hpre

theorem fold_spec (hw : 0 < w) (x : State w n) (xs : List Int) (z : Int) :
    (xs.foldlM insert? x).map value = some z ↔
      PrefixesFit w n (value x) xs ∧ value x + xs.sum = z := by
  induction xs generalizing x with
  | nil => simp [PrefixesFit, value_fits]
  | cons a xs ih =>
    rw [List.foldlM_cons, prefixes_cons]
    simp only [value_fits, true_and, List.sum_cons, ← Int.add_assoc]
    have h := insert_spec hw x a
    by_cases hf : Fits w n (value x + a)
    · rw [ite_eq_left hf] at h
      obtain ⟨y, hy, hv⟩ := Option.map_eq_some_iff.mp h
      simp [hy, ih, hv]
    · rw [ite_eq_right hf, Option.map_eq_none_iff] at h
      have hn : ¬ PrefixesFit w n (value x + a) xs := by
        intro hp
        exact hf (by simpa using hp [] (by simp))
      simp [h, hn]

theorem sum_spec (hw : 0 < w) (xs : List Int) (z : Int) :
    (sum? w n xs).map value = some z ↔ PrefixesFit w n 0 xs ∧ xs.sum = z := by
  simpa [sum?, value_zero] using fold_spec hw (zero w n) xs z

theorem reduce_spec (hw : 0 < w) (t : Tree) (z : Int) :
    (t.reduce? w n).map value = some z ↔ t.Safe w n ∧ t.terms.sum = z := by
  induction t generalizing z with
  | block xs => exact sum_spec hw xs z
  | join l r il ir =>
    simp only [Tree.reduce?, Tree.Safe, Tree.terms, List.sum_append]
    constructor
    · intro h
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨y, hy, hm⟩ := Option.bind_eq_some_iff.mp hy
      obtain ⟨hl, vl⟩ := (il (value x)).mp (by simp [hx])
      obtain ⟨hr, vr⟩ := (ir (value y)).mp (by simp [hy])
      have h := merge_spec hw x y
      rw [hm, Option.map_some] at h
      split at h
      · rename_i hf
        rw [vl, vr]
        exact ⟨⟨hl, hr, hf⟩, Option.some.inj h.symm⟩
      · contradiction
    · rintro ⟨⟨hl, hr, hf⟩, rfl⟩
      obtain ⟨x, hx, vx⟩ := Option.map_eq_some_iff.mp ((il _).mpr ⟨hl, rfl⟩)
      obtain ⟨y, hy, vy⟩ := Option.map_eq_some_iff.mp ((ir _).mpr ⟨hr, rfl⟩)
      simp [hx, hy, merge_spec hw, vx, vy, hf]

private theorem perm_sum {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  rw [List.sum_eq_foldl, List.sum_eq_foldl]
  exact h.foldl_eq' (by intros; omega) _

theorem weight_perm {xs ys : List Int} (h : xs.Perm ys) : weight xs = weight ys := by
  simp only [weight, List.sum_eq_foldl]
  exact (h.map Int.natAbs).foldl_eq' (by intros; omega) _

theorem reduce_eq_of_safe (hw : 0 < w) {a b : Tree} (ha : a.Safe w n) (hb : b.Safe w n)
    (hp : a.terms.Perm b.terms) : a.reduce? w n = b.reduce? w n := by
  obtain ⟨x, hx, vx⟩ := Option.map_eq_some_iff.mp ((reduce_spec hw a _).mpr ⟨ha, perm_sum hp⟩)
  obtain ⟨y, hy, vy⟩ := Option.map_eq_some_iff.mp ((reduce_spec hw b _).mpr ⟨hb, rfl⟩)
  rw [hx, hy, value_inj (vx.trans vy.symm)]

private theorem weight_append (xs ys : List Int) : weight (xs ++ ys) = weight xs + weight ys := by
  simp [weight, List.sum_append]

private theorem sum_le_weight (xs : List Int) : xs.sum.natAbs ≤ weight xs := by
  induction xs with
  | nil => simp [weight]
  | cons a xs ih =>
    simpa [weight] using Nat.le_trans (Int.natAbs_add_le a xs.sum) (Nat.add_le_add_left ih a.natAbs)

private theorem fits_of_weight {xs : List Int} (h : (weight xs : Int) < limit w n) :
    Fits w n xs.sum := by
  have := sum_le_weight xs
  unfold Fits
  omega

theorem safe_of_weight (t : Tree) (h : (weight t.terms : Int) < limit w n) : t.Safe w n := by
  induction t with
  | block xs =>
    intro pre hp
    obtain ⟨tail, rfl⟩ := hp
    simp only [Tree.terms, weight_append] at h
    rw [Int.zero_add]
    exact fits_of_weight (by omega)
  | join l r il ir =>
    have hf := fits_of_weight h
    simp only [Tree.terms, List.sum_append] at hf
    simp only [Tree.terms, weight_append] at h
    exact ⟨il (by omega), ir (by omega), hf⟩

theorem reduce_perm (hw : 0 < w) {a b : Tree} (hp : a.terms.Perm b.terms)
    (h : (weight a.terms : Int) < limit w n) : a.reduce? w n = b.reduce? w n := by
  exact reduce_eq_of_safe hw (safe_of_weight a h) (safe_of_weight b (by rwa [← weight_perm hp])) hp

theorem weight_le (xs : List Int) (m : Nat) (h : ∀ x ∈ xs, x.natAbs ≤ m) :
    weight xs ≤ xs.length * m := by
  induction xs with
  | nil => simp [weight]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simpa [weight, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add ha ht

theorem count_budget {xs : List Int} {k m : Nat} (hk : xs.length ≤ k)
    (hm : ∀ x ∈ xs, x.natAbs ≤ m) (h : ((k * m : Nat) : Int) < limit w n) :
    (weight xs : Int) < limit w n := by
  have := Nat.le_trans (weight_le xs m hm) (Nat.mul_le_mul_right m hk)
  omega

theorem bit_budget {xs : List Int} {e p : Nat} (hk : xs.length ≤ 2 ^ e)
    (hm : ∀ x ∈ xs, x.natAbs < 2 ^ p) (h : e + p ≤ w * n + (w - 1)) :
    (weight xs : Int) < limit w n := by
  apply count_budget hk (fun x hx => Nat.le_sub_one_of_lt (hm x hx))
  have ht := Nat.mul_lt_mul_of_pos_left
    (Nat.sub_lt (Nat.two_pow_pos p) (by decide : 0 < 1)) (Nat.two_pow_pos e)
  rw [← Nat.pow_add] at ht
  have hh := Nat.lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  have hc : ((2 ^ (w * n + (w - 1)) : Nat) : Int) = limit w n := Int.natCast_pow 2 _
  rw [← hc]
  exact Int.ofNat_lt.mpr hh

end Silmaril.Proofs.Numeric.Superaccumulator.Chunked
