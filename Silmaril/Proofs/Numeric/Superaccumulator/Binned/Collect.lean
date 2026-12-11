module

public import Silmaril.Numeric.Superaccumulator.Binned.Defs
import Silmaril.Proofs.Numeric.Superaccumulator.Binned.Map
import Silmaril.Proofs.Numeric.Superaccumulator.Binned.Bounds
import Silmaril.Proofs.Numeric.Superaccumulator.Binned.Grid

/-! Streaming reduction agrees with decomposition followed by ordinary reduction. -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Binned

open Silmaril.Numeric.Superaccumulator.Binned

variable {α : Type} (f : α → Option Term)

theorem collect_eq (xs : List α) : collect? f xs = (xs.mapM f).map reduce := by
  have aux (a : Acc) :
      xs.foldlM (fun z x => (f x).map (add z)) a =
        (xs.mapM f).map (fun ts => ts.foldl add a) := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldlM_cons, List.mapM_cons]
      cases f x <;> simp [ih]
      cases xs.mapM f <;> rfl
  exact aux ∅

theorem collect_grid (xs : List α) :
    (collect? f xs).map grid =
      xs.foldlM (fun z x => (f x).map (fun t => z + t.grid)) 0 := by
  have aux (a : Acc) :
      (xs.foldlM (fun z x => (f x).map (add z)) a).map grid =
        xs.foldlM (fun z x => (f x).map (fun t => z + t.grid)) (grid a) := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldlM_cons, List.foldlM_cons]
      cases f x <;> simp [ih, add, grid_deposit, Term.grid]
  exact aux ∅

theorem collect_append (xs ys : List α) :
    collect? f (xs ++ ys) = (collect? f xs).bind (fun a => (collect? f ys).map (merge a)) := by
  simp only [collect_eq, List.mapM_append]
  cases xs.mapM f <;> cases ys.mapM f <;> simp [reduce_append]

private theorem collect_cons (x : α) (xs : List α) :
    collect? f (x :: xs) = (f x).bind (fun t => (collect? f xs).map (fun a => add a t)) := by
  simp only [collect_eq, List.mapM_cons]
  cases f x <;> cases xs.mapM f <;> simp [reduce_cons]

theorem collect_perm {xs ys : List α} (h : xs.Perm ys) : collect? f xs = collect? f ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [collect_cons, collect_cons, ih]
  | swap x y xs =>
    simp only [collect_eq, List.mapM_cons]
    cases f x <;> cases f y <;> cases xs.mapM f <;> simp
    exact reduce_perm (.swap _ _ _)
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem collect_bounds {last p : Nat} (hf : ∀ x t, f x = some t → t.Fits last p)
    {xs : List α} {a : Acc} (h : collect? f xs = some a) :
    Valid last p a ∧ a.size ≤ xs.length ∧
      ∀ (i : Nat) (b : Bin), a[i]? = some b → b.count ≤ xs.length := by
  have aux (ys : List α) (ts : List Term) (he : ys.mapM f = some ts) :
      ts.length = ys.length ∧ ∀ t ∈ ts, t.Fits last p := by
    induction ys generalizing ts with
    | nil => simp at he; subst ts; simp
    | cons x ys ih =>
      rw [List.mapM_cons] at he
      cases hx : f x <;> cases hy : ys.mapM f <;> simp [hx, hy] at he
      subst ts
      obtain ⟨hl, ht⟩ := ih _ hy
      simp [hl, hf _ _ hx]
      exact ht
  rw [collect_eq] at h
  cases he : xs.mapM f <;> simp [he] at h
  subst a
  obtain ⟨hl, ht⟩ := aux _ _ he
  rw [← hl]
  exact ⟨valid_reduce ht, size_reduce _, fun _ _ hb => count_le_length hb⟩

end Silmaril.Proofs.Numeric.Superaccumulator.Binned
