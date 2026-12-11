module

public import Silmaril.Numeric.Superaccumulator.Binned.Defs

/-! Pointwise addition, sparse support and order independence. -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Binned

open Silmaril.Numeric.Superaccumulator.Binned

@[simp] private theorem combine_none (a : Option Bin) : combine a none = a := by
  cases a <;> rfl

@[simp] private theorem none_combine (a : Option Bin) : combine none a = a := by
  cases a <;> rfl

private theorem combine_assoc (a b c : Option Bin) :
    combine (combine a b) c = combine a (combine b c) := by
  cases a <;> cases b <;> cases c <;> simp [combine, Bin.plus, Nat.add_assoc, Int.add_assoc]

private theorem combine_comm (a b : Option Bin) : combine a b = combine b a := by
  cases a <;> cases b <;> simp [combine, Bin.plus, Nat.add_comm, Int.add_comm]

theorem lookup_deposit (a : Acc) (k : Nat) (b : Bin) (i : Nat) :
    (deposit a k b)[i]? = combine a[i]? (if k = i then some b else none) := by
  by_cases h : k = i <;> simp [deposit, Std.ExtTreeMap.getElem?_alter, h]

private theorem fold_absent (xs : List (Nat × Bin)) (a : Acc) (i : Nat)
    (h : i ∉ xs.map Prod.fst) :
    (xs.foldl (fun z x => deposit z x.1 x.2) a)[i]? = a[i]? := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih _ h.2, lookup_deposit, ite_eq_right (Ne.symm h.1), combine_none]

private theorem fold_present (xs : List (Nat × Bin)) (a : Acc) (i : Nat) (b : Bin)
    (hd : (xs.map Prod.fst).Nodup) (h : (i, b) ∈ xs) :
    (xs.foldl (fun z x => deposit z x.1 x.2) a)[i]? = combine a[i]? (some b) := by
  induction xs generalizing a with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hd
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · rw [fold_absent _ _ _ hd.1, lookup_deposit, ite_eq_left rfl]
    · have hn : x.1 ≠ i := fun e => hd.1 (e ▸ List.mem_map.mpr ⟨(i, b), hm, rfl⟩)
      rw [ih _ hd.2 hm, lookup_deposit, ite_eq_right hn, combine_none]

theorem lookup_merge (a b : Acc) (i : Nat) :
    (merge a b)[i]? = combine a[i]? b[i]? := by
  rw [merge, Std.ExtTreeMap.foldl_eq_foldl_toList]
  cases h : b[i]? with
  | none =>
    rw [combine_none, fold_absent]
    simp [Std.ExtTreeMap.mem_iff_isSome_getElem?, h]
  | some v =>
    apply fold_present
    · simpa using b.nodup_keys
    · exact Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr h

theorem merge_assoc (a b c : Acc) : merge (merge a b) c = merge a (merge b c) := by
  apply Std.ExtTreeMap.ext_getElem?
  intro i
  simp only [lookup_merge, combine_assoc]

theorem merge_comm (a b : Acc) : merge a b = merge b a := by
  apply Std.ExtTreeMap.ext_getElem?
  intro i
  rw [lookup_merge, lookup_merge, combine_comm]

theorem merge_empty (a : Acc) : merge a ∅ = a := by
  apply Std.ExtTreeMap.ext_getElem?
  intro i
  simp [lookup_merge]

theorem merge_add (a b : Acc) (t : Term) : merge a (add b t) = add (merge a b) t := by
  apply Std.ExtTreeMap.ext_getElem?
  intro i
  simp only [add, lookup_merge, lookup_deposit, combine_assoc]

private theorem foldl_merge (ts : List Term) (a b : Acc) :
    ts.foldl add (merge a b) = merge a (ts.foldl add b) := by
  induction ts generalizing b with
  | nil => rfl
  | cons t ts ih => rw [List.foldl_cons, List.foldl_cons, ← merge_add, ih]

theorem foldl_add (ts : List Term) (a : Acc) : ts.foldl add a = merge a (reduce ts) := by
  simpa only [merge_empty, reduce] using foldl_merge ts a ∅

theorem reduce_append (xs ys : List Term) :
    reduce (xs ++ ys) = merge (reduce xs) (reduce ys) := by
  unfold reduce
  rw [List.foldl_append, foldl_add]
  rfl

theorem reduce_cons (t : Term) (ts : List Term) : reduce (t :: ts) = add (reduce ts) t := by
  change ts.foldl add (add ∅ t) = _
  rw [foldl_add, merge_comm, merge_add, merge_empty]

private theorem add_commute (a : Acc) (x y : Term) :
    add (add a x) y = add (add a y) x := by
  apply Std.ExtTreeMap.ext_getElem?
  intro i
  simp only [add, lookup_deposit, combine_assoc]
  rw [combine_comm (if x.index = i then _ else _)]

theorem reduce_perm {xs ys : List Term} (h : xs.Perm ys) : reduce xs = reduce ys := by
  induction h with
  | nil => rfl
  | cons t _ ih => rw [reduce_cons, reduce_cons, ih]
  | swap x y ts => simp only [reduce_cons, add_commute]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem lookup_reduce (ts : List Term) (i : Nat) :
    let hits := ts.filter (·.index == i)
    (reduce ts)[i]? = if hits = [] then none
      else some ⟨hits.length, (hits.map Term.coeff).sum⟩ := by
  induction ts with
  | nil => simp [reduce]
  | cons t ts ih =>
    simp only [reduce_cons, add, lookup_deposit, ih, List.filter_cons]
    by_cases h : t.index = i
    · cases ts.filter (·.index == i) <;> simp [h, combine, Bin.plus, Int.add_comm]
    · simp [h]

theorem reduce_chunks (chunks : List (List Term)) :
    (chunks.map reduce).foldl merge ∅ = reduce chunks.flatten := by
  have aux (a : Acc) : (chunks.map reduce).foldl merge a = merge a (reduce chunks.flatten) := by
    induction chunks generalizing a with
    | nil => simp [reduce, merge_empty]
    | cons ts cs ih => simp only [List.map_cons, List.foldl_cons, ih, List.flatten_cons,
        reduce_append, merge_assoc]
  rw [aux, merge_comm, merge_empty]

end Silmaril.Proofs.Numeric.Superaccumulator.Binned
