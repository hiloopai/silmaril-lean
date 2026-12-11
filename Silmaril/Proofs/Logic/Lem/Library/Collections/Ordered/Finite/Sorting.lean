module

public import Silmaril.Logic.Lem.Library.Collections.Ordered.Finite.Defs
public import Silmaril.Logic.Lem.Library.Collections.Sets.Thms
public import Silmaril.Logic.Lem.Library.Lists.Sorting.Thms
import all Init.Data.List.Sort.Basic

namespace Silmaril.Logic.Lem.Library.Collections.Ordered.Proofs
open Lists.Sorting Sets
open List.MergeSort.Internal

variable {α : Type} {s : Set α} {p q : α → α → Bool} {xs ys : List α}

public theorem permutes (h : Enumerates s xs) (e : ys.Perm xs) : Enumerates s ys :=
  ⟨e.nodup_iff.mpr h.1, fun x => e.mem_iff.trans (h.2 x)⟩

-- Comparisons during a merge only cross the disjoint halves.
private theorem merge_eq (off : ∀ x y, x ≠ y → p x y = q x y) (nd : xs.Nodup) :
    xs.mergeSort p = xs.mergeSort q := by
  induction xs, p using List.mergeSort.induct with
  | case1 | case2 => simp
  | case3 a b xs p lr _ _ il ir =>
    have nd' : (lr.1.val ++ lr.2.val).Nodup := by
      rwa [show lr.1.val ++ lr.2.val = a :: b :: xs from splitInTwo_fst_append_splitInTwo_snd _]
    obtain ⟨hl, hr, disj⟩ := List.nodup_append.mp nd'
    rw [List.mergeSort.eq_3, List.mergeSort.eq_3]
    change (lr.1.val.mergeSort p).merge (lr.2.val.mergeSort p) p = _
    rw [il off hl, ir off hr]
    simpa only [List.map_id] using (List.map_merge (f := id) (r := p) (s := q)
      (l := lr.1.val.mergeSort q) (l' := lr.2.val.mergeSort q)
      (fun x hx y hy => off x y (disj x (List.mem_mergeSort.mp hx) y (List.mem_mergeSort.mp hy))))

private theorem insertion_eq (off : ∀ x y, x ≠ y → p x y = q x y) (nd : xs.Nodup) :
    xs.insertionSort (R p) = xs.insertionSort (R q) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [List.insertionSort_cons, List.insertionSort_cons, ih tail]
    simpa only [List.map_id, id_eq] using (List.map_orderedInsert (R p) (R q) id
      (xs.insertionSort (R q)) x (fun y hy => Bool.eq_iff_iff.mp
        (off x y (fun e => fresh (e ▸ (List.perm_insertionSort _ _).mem_iff.mp hy)))))

public theorem ordered_eq (fin : s.Finite) (off : ∀ x y, x ≠ y → p x y = q x y) :
    Sets.ordered fin p = Sets.ordered fin q :=
  merge_eq off (enumerate_spec fin).1

variable [Std.Total (R q)] [IsTrans α (R q)] [Std.Antisymm (R q)]

public theorem unique (fin : s.Finite) (off : ∀ x y, x ≠ y → p x y = q x y) :
    Enumerates s xs ∧ xs.Pairwise (R p) ↔ xs = Sets.ordered fin p := by
  rw [ordered_eq fin off, ← ordered_unique fin q (IsTrans.trans (r := R q))
    (fun a b => Bool.or_eq_true_iff.mpr (Std.Total.total (r := R q) a b)) (Std.Antisymm.antisymm (r := R q))]
  constructor
  · rintro ⟨en, pw⟩
    exact ⟨en, (pw.and en.1).imp (fun h => (off _ _ h.2).symm.trans h.1)⟩
  · rintro ⟨en, pw⟩
    exact ⟨en, (pw.and en.1).imp (fun h => (off _ _ h.2).trans h.1)⟩

public theorem algorithms (fin : s.Finite) (off : ∀ x y, x ≠ y → p x y = q x y)
    (en : Enumerates s xs) :
    xs.insertionSort (R p) = Sets.ordered fin p ∧ qsort q xs = Sets.ordered fin p := by
  rw [insertion_eq off en.1, ordered_eq fin off, ← sort_isa, ← sort_hol]
  have eq := (unique fin (p := q) (q := q) (fun _ _ _ => rfl)).mp
    ⟨permutes en (insertSort_perm q xs), insertSort_sorted q xs⟩
  exact ⟨eq, eq⟩

public theorem singleton (fin : s.Finite) (off : ∀ x y, x ≠ y → p x y = q x y) :
    candidates p s = {Sets.ordered fin p} := by
  ext ys
  constructor
  · rintro ⟨xs, en, rfl⟩
    exact (algorithms fin off en).1
  · rintro rfl
    exact ⟨_, enumerate_spec fin, (algorithms fin off (enumerate_spec fin)).1⟩

public theorem candidate_enumerates (h : xs ∈ candidates p s) : Sets.Enumerates s xs := by
  obtain ⟨ys, en, rfl⟩ := h
  exact permutes en (List.perm_insertionSort _ _)

public theorem disagreement (fin : (Set.univ : Set Bool).Finite) :
    Sets.ordered fin (fun _ _ => false) ≠ Sets.ordered fin (fun _ _ => true) := by
  have pair : Sets.Enumerates Set.univ [false,true] := ⟨by decide, by simp⟩
  have en := Sets.enumerate_spec fin
  have len := (en.perm pair).length_eq
  obtain ⟨a,b,eq⟩ := List.length_eq_two.mp len
  have nd := en.1
  rw [eq] at nd
  have ne : a ≠ b := by simpa using nd
  unfold Sets.ordered
  rw [eq, show [a,b] = [a] ++ [b] from rfl]
  rw [List.mergeSort_append [a] [b] (by simp) (by simp),
    List.mergeSort_append [a] [b] (by simp) (by simp)]
  simp [ne]

private theorem insert_false (x : α) (xs : List α) :
    List.orderedInsert (R (fun _ _ => false)) x xs = xs ++ [x] := by
  induction xs with
  | nil => simp
  | cons y xs ih => simp [R, ih]

private theorem sort_false (xs : List α) :
    xs.insertionSort (R (fun _ _ => false)) = xs.reverse := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.insertionSort_cons, insert_false, ih]

private theorem sort_true (xs : List α) :
    xs.insertionSort (R (fun _ _ => true)) = xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.insertionSort_cons, ih]
    cases xs <;> simp [R]

public theorem constant_candidates (s : Set α) :
    candidates (fun _ _ => false) s = candidates (fun _ _ => true) s := by
  ext ys
  constructor
  · intro h
    exact ⟨ys, candidate_enumerates h, sort_true ys⟩
  · intro h
    have en := candidate_enumerates h
    exact ⟨ys.reverse, ⟨by simpa using en.1, by simpa using en.2⟩, by simp [sort_false]⟩

public theorem compare_possible {A : HOL.Pointed} (u v : A.carrier → Bool) (ne : u ≠ v)
    (cmp : A.carrier → A.carrier → Ordering) (o : Ordering) :
    ∃ f : FunctionAt A, setCompareBy f cmp u v = o := by
  classical
  cases o with
  | lt => exact ⟨fun _ s => if s = v then [A.point] else [], by simp [setCompareBy, ne, List.compareLex_nil_cons]⟩
  | eq => exact ⟨fun _ _ => [], List.compareLex_nil_nil⟩
  | gt => exact ⟨fun _ s => if s = v then [] else [A.point], by simp [setCompareBy, ne, List.compareLex_cons_nil]⟩

end Silmaril.Logic.Lem.Library.Collections.Ordered.Proofs
