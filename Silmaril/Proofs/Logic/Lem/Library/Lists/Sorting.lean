module

public import Silmaril.Logic.Lem.Library.Lists.Sorting.Defs

public section
namespace Silmaril.Logic.Lem.Library.Lists.Sorting.Proofs
variable {α : Type} (p : α → α → Bool)

theorem sorted_hol (l : List α) : isSortedBy p l = true ↔ l.IsChain (R p) := by
  induction l with
  | nil => simp [isSortedBy]
  | cons x xs ih => cases xs <;> simp_all [isSortedBy, List.isChain_cons_cons]

theorem part_eq (f : α → Bool) (xs a b : List α) :
    part f xs a b = (xs.reverse.filter f ++ a, xs.reverse.filter (fun y => !f y) ++ b) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih => cases hx : f x <;> simp [part, ih, hx, List.filter_append, List.append_assoc]

theorem insert_cons (e x : α) (xs : List α) :
    insertBy p e (x :: xs) = if p x e then x :: insertBy p e xs else e :: x :: xs := by
  simp only [insertBy, List.orderedInsert_cons, R, ite_not]

theorem insert_sorted [Std.Total (R p)] [IsTrans α (R p)] (e : α) (xs : List α)
    (h : xs.Pairwise (R p)) : (insertBy p e xs).Pairwise (R p) := by
  induction xs with
  | nil => simp [insertBy]
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.pairwise_cons.mp h
    rw [insert_cons]
    split
    next hxe =>
      refine List.pairwise_cons.mpr ⟨?_, ih hs⟩
      intro y hy
      rcases (List.mem_orderedInsert _).mp hy with rfl | hy
      · exact hxe
      · exact hx y hy
    next hxe =>
      have hex := (total_of (R p) e x).resolve_right hxe
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, h⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hex
      · exact trans_of (R p) hex (hx y hy)

private theorem insert_first [Std.Antisymm (R p)] (e : α) (xs : List α)
    (h : ∀ y ∈ xs, R p e y) : insertBy p e xs = e :: xs := by
  induction xs with
  | nil => simp [insertBy]
  | cons x xs ih =>
    rw [insert_cons]
    split
    next hxe =>
      have eq : x = e := antisymm_of (R p) hxe (h x (by simp))
      rw [ih (fun y hy => h y (List.mem_cons_of_mem x hy)), eq]
    next => rfl

theorem insert_eq [Std.Total (R p)] [Std.Antisymm (R p)] (e : α) (xs : List α)
    (h : xs.Pairwise (R p)) : insertBy p e xs = List.orderedInsert (R p) e xs := by
  induction xs with
  | nil => simp [insertBy]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp h
    rw [insert_cons, List.orderedInsert_cons]
    by_cases hxe : R p x e
    · rw [ite_eq_left hxe]
      by_cases hex : R p e x
      · have eq : x = e := antisymm_of (R p) hxe hex
        subst x
        rw [ite_eq_left hex, insert_first p e xs hx]
      · rw [ite_eq_right hex, ih ht]
    · rw [ite_eq_right hxe, ite_eq_left ((total_of (R p) e x).resolve_right hxe)]

theorem insertSort_perm (l : List α) : (insertSortBy p l).Perm l := by
  suffices h : ∀ a, (l.foldl (fun acc e => insertBy p e acc) a).Perm (a ++ l) from h []
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro a
    exact (ih (insertBy p x a)).trans
      (((List.perm_orderedInsert _ x a).append_right xs).trans List.perm_middle.symm)

theorem insertSort_sorted [Std.Total (R p)] [IsTrans α (R p)] (l : List α) :
    (insertSortBy p l).Pairwise (R p) := by
  suffices h : ∀ a : List α, a.Pairwise (R p) →
      (l.foldl (fun acc e => insertBy p e acc) a).Pairwise (R p) from h [] .nil
  induction l with
  | nil => exact fun _ ha => ha
  | cons x xs ih => exact fun a ha => ih _ (insert_sorted p x a ha)

theorem qsort_perm (l : List α) : (qsort p l).Perm l := by
  fun_induction qsort p l with
  | case1 => rfl
  | case2 x xs ih ih' =>
    exact ((ih.append (ih'.cons x)).trans List.perm_middle).trans
      (((List.filter_append_perm _ xs.reverse).trans xs.reverse_perm).cons x)

theorem qsort_sorted [Std.Total (R p)] [IsTrans α (R p)] (l : List α) :
    (qsort p l).Pairwise (R p) := by
  fun_induction qsort p l with
  | case1 => exact .nil
  | case2 x xs ih ih' =>
    have lo : ∀ y ∈ qsort p (lower p x xs), R p y x := by
      intro y hy
      exact (List.mem_filter.mp ((qsort_perm p _).mem_iff.mp hy)).2
    have hi : ∀ y ∈ qsort p (upper p x xs), R p x y := by
      intro y hy
      have h := (List.mem_filter.mp ((qsort_perm p _).mem_iff.mp hy)).2
      exact (total_of (R p) x y).resolve_right (by simpa [R] using h)
    refine List.pairwise_append.mpr ⟨ih, List.pairwise_cons.mpr ⟨hi, ih'⟩, ?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact lo a ha
    · exact trans_of (R p) (lo a ha) (hi b hb)

theorem trans_iff :
    (∀ xs, isSortedBy p xs = true ↔ xs.Pairwise (R p)) ↔ IsTrans α (R p) := by
  constructor
  · intro h
    refine ⟨fun x y z hxy hyz => ?_⟩
    have adj : isSortedBy p [x, y, z] = true := by
      simpa [isSortedBy, R] using And.intro hxy hyz
    exact (List.pairwise_cons.mp ((h _).mp adj)).1 z (by simp)
  · intro h xs
    let _ := h
    rw [sorted_hol]
    exact ⟨List.IsChain.pairwise, List.Pairwise.isChain⟩

theorem insert_preserves_iff :
    (∀ e xs, isSortedBy p xs = true → isSortedBy p (insertBy p e xs) = true) ↔ Std.Total (R p) := by
  constructor
  · intro h
    refine ⟨fun x y => ?_⟩
    by_cases c : p x y = true
    · exact .inl c
    · have sorted := h y [x] (by simp [isSortedBy])
      rw [insert_cons, ite_eq_right c] at sorted
      exact .inr (by simpa [isSortedBy, R] using sorted)
  · intro ht e xs hs
    let _ := ht
    induction xs with
    | nil => simp [insertBy, isSortedBy]
    | cons x xs ih =>
      rw [insert_cons]
      split
      next hxe =>
        cases xs with
        | nil => simp [insertBy, isSortedBy, hxe]
        | cons y ys =>
          simp only [isSortedBy, Bool.and_eq_true] at hs
          have tail := ih hs.2
          rw [insert_cons] at tail ⊢
          cases c : p y e <;> simp_all [isSortedBy]
      next hxe =>
        have hex : p e x = true := (total_of (R p) e x).resolve_right hxe
        simp [isSortedBy, hs, hex]

end Silmaril.Logic.Lem.Library.Lists.Sorting.Proofs
