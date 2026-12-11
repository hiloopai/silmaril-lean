module

public import Silmaril.Numeric.Superaccumulator.Binned.Defs
import Silmaril.Proofs.Numeric.Superaccumulator.Binned.Map

/-! Isolate a single key in the ordered traversal to prove the grid homomorphism. -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Binned

open Silmaril.Numeric.Superaccumulator.Binned

theorem grid_product (x y : Term) : (x.product y).grid = x.grid * y.grid := by
  simp only [Term.grid, Term.product, Int.pow_add]
  ac_rfl

private theorem nodup (a : Acc) : a.toList.Nodup := by
  apply a.distinct_keys_toList.imp
  intro x y h e
  subst y
  simp at h

private theorem isolate (a : Acc) (i : Nat) (b : Bin) (h : a[i]? = some b) :
    a.toList.Perm ((i, b) :: (a.erase i).toList) := by
  have hd : ((i, b) :: (a.erase i).toList).Nodup := by simp [nodup]
  apply (List.perm_ext_iff_of_nodup (nodup a) hd).mpr
  rintro ⟨j, v⟩
  by_cases e : i = j
  · subst j
    simp [h, eq_comm]
  · simp [Std.ExtTreeMap.getElem?_erase, e, Ne.symm e]

private def step (z : Int) (entry : Nat × Bin) : Int :=
  z + entry.2.coeff * 2 ^ entry.1

private theorem fold_shift (xs : List (Nat × Bin)) (z w : Int) :
    xs.foldl step (z + w) = z + xs.foldl step w := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, step, Int.add_assoc, ih]

private theorem grid_list (a : Acc) : grid a = a.toList.foldl step 0 :=
  Std.ExtTreeMap.foldl_eq_foldl_toList

private theorem grid_split (a : Acc) (i : Nat) :
    grid a = (a[i]?.getD ⟨0, 0⟩).coeff * 2 ^ i + grid (a.erase i) := by
  cases h : a[i]? with
  | none =>
    have e : a.erase i = a := by
      apply Std.ExtTreeMap.ext_getElem?
      intro j
      by_cases hj : i = j
      · subst j; simp [h]
      · simp [Std.ExtTreeMap.getElem?_erase, hj]
    simp [e]
  | some b =>
    have perm := isolate a i b h
    rw [grid_list, grid_list, perm.foldl_eq' (f := step) (by intros; unfold step; omega)]
    simpa [step] using fold_shift (a.erase i).toList (b.coeff * 2 ^ i) 0

theorem grid_deposit (a : Acc) (i : Nat) (b : Bin) :
    grid (deposit a i b) = grid a + b.coeff * 2 ^ i := by
  have e : (deposit a i b).erase i = a.erase i := by
    apply Std.ExtTreeMap.ext_getElem?
    intro j
    by_cases h : i = j <;> simp [Std.ExtTreeMap.getElem?_erase, deposit,
      Std.ExtTreeMap.getElem?_alter, h]
  rw [grid_split (deposit a i b) i, grid_split a i, e, lookup_deposit]
  cases a[i]? <;> simp [combine, Bin.plus, Int.add_mul] <;> omega

theorem grid_merge (a b : Acc) : grid (merge a b) = grid a + grid b := by
  rw [merge, Std.ExtTreeMap.foldl_eq_foldl_toList, grid_list b]
  generalize b.toList = xs
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, grid_deposit, List.foldl_cons]
    have := fold_shift xs (x.2.coeff * 2 ^ x.1) 0
    simp only [step, Int.zero_add, Int.add_zero] at *
    omega

theorem grid_reduce (ts : List Term) :
    grid (reduce ts) = ts.foldl (fun z t => z + t.grid) 0 := by
  have aux (a : Acc) : grid (ts.foldl add a) = ts.foldl (fun z t => z + t.grid) (grid a) := by
    induction ts generalizing a with
    | nil => rfl
    | cons t ts ih => rw [List.foldl_cons, ih, List.foldl_cons, add, grid_deposit]; rfl
  exact aux ∅

end Silmaril.Proofs.Numeric.Superaccumulator.Binned
