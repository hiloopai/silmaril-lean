module

public import Silmaril.Numeric.Superaccumulator.Defs

/-! # Merge, reduction trees and signed capacity -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator

open Silmaril.Numeric.Superaccumulator Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std

variable {F : Interchange} {k : Kind} {α : Type}

theorem merge_assoc (a b c : State F k) : (a.merge b).merge c = a.merge (b.merge c) := by
  simp [State.merge, Summary.merge, add_assoc, Bool.or_assoc]

theorem merge_comm (a b : State F k) : a.merge b = b.merge a := by
  simp [State.merge, Summary.merge, add_comm, Bool.or_comm]

theorem merge_empty (a : State F k) : a.merge {} = a := by
  simp [State.merge, Summary.merge]

theorem empty_merge (a : State F k) : State.merge {} a = a := by
  rw [merge_comm, merge_empty]

theorem merge_value (a b : State F k) : (a.merge b).value = a.value + b.value := by
  simp [State.value, State.merge, add_mul]

theorem foldl_merge (f : α → State F k) (xs : List α) (a : State F k) :
    xs.foldl (fun acc x => acc.merge (f x)) a = a.merge (reduce f xs) := by
  induction xs generalizing a with
  | nil => exact (merge_empty a).symm
  | cons x xs ih =>
    unfold reduce
    rw [List.foldl_cons, List.foldl_cons, empty_merge, ih (a.merge (f x)), ih (f x), merge_assoc]

theorem reduce_cons (f : α → State F k) (x : α) (xs : List α) :
    reduce f (x :: xs) = (f x).merge (reduce f xs) := by
  unfold reduce
  rw [List.foldl_cons, empty_merge, foldl_merge]
  rfl

theorem reduce_append (f : α → State F k) (xs ys : List α) :
    reduce f (xs ++ ys) = (reduce f xs).merge (reduce f ys) := by
  unfold reduce
  rw [List.foldl_append, foldl_merge]
  rfl

theorem reduce_perm (f : α → State F k) {xs ys : List α} (h : xs.Perm ys) :
    reduce f xs = reduce f ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [reduce_cons, reduce_cons, ih]
  | swap a b xs =>
    simp only [reduce_cons, ← merge_assoc]
    rw [merge_comm (f b) (f a)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem reduction_eq {f : α → State F k} {xs : List α} {a : State F k}
    (h : Reduction f xs a) : a = reduce f xs := by
  induction h with
  | empty => rfl
  | leaf x => exact (empty_merge (f x)).symm
  | join _ _ ih₁ ih₂ => rw [reduce_append, ih₁, ih₂]
  | reorder _ hp ih => exact ih.trans (reduce_perm f hp)

theorem reduce_total (f : α → State F k) (xs : List α) :
    (reduce f xs).total = (xs.map (fun x => (f x).total)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [reduce_cons, State.merge, ih, List.map_cons, List.sum_cons]

theorem merge_bounded {a b : State F k} (ha : a.Bounded) (hb : b.Bounded) :
    (a.merge b).Bounded := by
  unfold State.Bounded State.merge
  rw [Nat.cast_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem reduce_capacity (f : α → State F k) (xs : List α)
    (h : ∀ x, (f x).count = 1 ∧ |(f x).total| < (2 : ℤ) ^ termBits F k) :
    (reduce f xs).count = xs.length ∧ (reduce f xs).Bounded := by
  induction xs with
  | nil => simp [reduce, State.Bounded]
  | cons x xs ih =>
    obtain ⟨hc, ht⟩ := h x
    rw [reduce_cons]
    refine ⟨by simp [State.merge, hc, ih.1, Nat.add_comm], merge_bounded ?_ ih.2⟩
    simp only [State.Bounded, hc, Nat.cast_one, one_mul]
    omega

theorem signed_capacity {a : State F k} (h : a.Bounded) {n : ℕ} (hc : a.count ≤ n) :
    -(2 : ℤ) ^ (width F k n - 1) ≤ a.total ∧ a.total < 2 ^ (width F k n - 1) := by
  have hn : (a.count : ℤ) ≤ 2 ^ Nat.clog 2 n := by
    exact_mod_cast hc.trans (Nat.le_pow_clog (by decide : 1 < 2) n)
  have hp : (0 : ℤ) < 2 ^ termBits F k := by positivity
  have ht : |a.total| < (2 : ℤ) ^ (width F k n - 1) := calc
    _ ≤ (a.count : ℤ) * (2 ^ termBits F k - 1) := h
    _ ≤ 2 ^ Nat.clog 2 n * (2 ^ termBits F k - 1) :=
      mul_le_mul_of_nonneg_right hn (by omega)
    _ < 2 ^ Nat.clog 2 n * 2 ^ termBits F k :=
      mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = _ := by rw [width, Nat.add_sub_cancel, pow_add, mul_comm]
  exact ⟨(abs_lt.mp ht).1.le, (abs_lt.mp ht).2⟩

end Silmaril.Proofs.Numeric.Superaccumulator
