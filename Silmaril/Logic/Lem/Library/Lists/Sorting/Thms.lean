module

public import Silmaril.Logic.Lem.Library.Lists.Sorting.Defs
import Silmaril.Proofs.Logic.Lem.Library.Lists.Sorting

public section
namespace Silmaril.Logic.Lem.Library.Lists.Sorting
variable {α : Type} (p : α → α → Bool)

theorem sorted_hol (l : List α) : isSortedBy p l = true ↔ l.IsChain (R p) :=
  Proofs.sorted_hol p l

theorem sorted_isa [IsTrans α (R p)] (l : List α) : isSortedBy p l = true ↔ l.Pairwise (R p) := by
  rw [sorted_hol]
  exact ⟨List.IsChain.pairwise, List.Pairwise.isChain⟩

/-- HOL4 PARTITION is Lem reversePartition. Reversing the input again
recovers the ordinary stable partition. -/
theorem part_eq (f : α → Bool) (xs a b : List α) :
    part f xs a b = (xs.reverse.filter f ++ a, xs.reverse.filter (fun y => !f y) ++ b) :=
  Proofs.part_eq f xs a b

theorem qsort_cons (x : α) (xs : List α) :
    qsort p (x :: xs) = let s := part (fun y => p y x) xs [] []
      qsort p s.1 ++ x :: qsort p s.2 := by
  rw [qsort, part_eq]
  simp [lower, upper]

theorem insert_cons (e x : α) (xs : List α) :
    insertBy p e (x :: xs) = if p x e then x :: insertBy p e xs else e :: x :: xs :=
  Proofs.insert_cons p e x xs

theorem insert_sorted [Std.Total (R p)] [IsTrans α (R p)] (e : α) (xs : List α)
    (h : xs.Pairwise (R p)) : (insertBy p e xs).Pairwise (R p) :=
  Proofs.insert_sorted p e xs h

/-- Identify a curried source implementation from the two original
equations, without any sorting hypotheses. -/
theorem insert_source (ins : α → List α → List α) (z : ∀ e, ins e [] = [e])
    (s : ∀ e x xs, ins e (x :: xs) = if p x e then x :: ins e xs else e :: x :: xs) :
    ins = insertBy p := by
  funext e xs
  induction xs with
  | nil => simp [insertBy, z]
  | cons x xs ih => rw [s, ih, insert_cons]

theorem insert_eq [Std.Total (R p)] [IsTrans α (R p)] [Std.Antisymm (R p)]
    (e : α) (xs : List α) (h : xs.Pairwise (R p)) :
    insertBy p e xs = List.orderedInsert (R p) e xs := by
  exact List.Perm.eq_of_pairwise' (insert_sorted p e xs h) (h.orderedInsert e xs)
    ((List.perm_orderedInsert _ e xs).trans (List.perm_orderedInsert _ e xs).symm)

theorem insertSort_perm (l : List α) : (insertSortBy p l).Perm l :=
  Proofs.insertSort_perm p l

theorem insertSort_sorted [Std.Total (R p)] [IsTrans α (R p)] (l : List α) :
    (insertSortBy p l).Pairwise (R p) :=
  Proofs.insertSort_sorted p l

theorem sort_isa [Std.Total (R p)] [IsTrans α (R p)] [Std.Antisymm (R p)] (l : List α) :
    insertSortBy p l = List.insertionSort (R p) l := by
  exact List.Perm.eq_of_pairwise' (insertSort_sorted p l) (List.pairwise_insertionSort _ l)
    ((insertSort_perm p l).trans (List.perm_insertionSort _ l).symm)

theorem qsort_perm (l : List α) : (qsort p l).Perm l :=
  Proofs.qsort_perm p l

theorem qsort_sorted [Std.Total (R p)] [IsTrans α (R p)] (l : List α) :
    (qsort p l).Pairwise (R p) :=
  Proofs.qsort_sorted p l

theorem sort_hol [Std.Total (R p)] [IsTrans α (R p)] [Std.Antisymm (R p)] (l : List α) :
    insertSortBy p l = qsort p l := by
  exact List.Perm.eq_of_pairwise' (insertSort_sorted p l) (qsort_sorted p l)
    ((insertSort_perm p l).trans (qsort_perm p l).symm)

theorem nontransitive :
    let next := fun (x y : Nat) => x + 1 == y
    isSortedBy next [0, 1, 2] = true ∧ ¬ [0, 1, 2].Pairwise (R next) := by decide

theorem unsorted_insert :
    let le := fun (x y : Nat) => decide (x ≤ y)
    insertBy le 1 [1, 0] ≠ List.orderedInsert (R le) 1 [1, 0] := by simp [insertBy, R]

theorem qsort_ties :
    let tied := fun (_ _ : Bool) => true
    insertSortBy tied [false, true] ≠ qsort tied [false, true] := by
  simp [qsort, lower, upper, insertSortBy, insertBy, R]

/-- Agreement on every input forces transitivity, already on triples. -/
theorem trans_iff :
    (∀ xs, isSortedBy p xs = true ↔ xs.Pairwise (R p)) ↔ IsTrans α (R p) :=
  Proofs.trans_iff p

/-- For adjacent sortedness as in Sorting.insertBy_1, totality
is necessary and sufficient, even without transitivity. -/
theorem insert_preserves_iff :
    (∀ e xs, isSortedBy p xs = true → isSortedBy p (insertBy p e xs) = true) ↔ Std.Total (R p) :=
  Proofs.insert_preserves_iff p

end Silmaril.Logic.Lem.Library.Lists.Sorting
