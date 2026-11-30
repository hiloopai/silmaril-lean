module
public import Silmaril.Formats.Sqlite.Integrity.Physical.Defs
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Sort
import Mathlib.Tactic.IntervalCases

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity

open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity

theorem adjacentOk_iff {α : Type} (r : α → α → Bool) :
    ∀ l : List α, adjacentOk r l = true ↔ l.IsChain (fun a b => r a b = true)
  | [] => by simp [adjacentOk]
  | [_] => by simp [adjacentOk]
  | a :: b :: rest => by
    rw [adjacentOk, Bool.and_eq_true, adjacentOk_iff r (b :: rest), List.isChain_cons_cons]

theorem insertBy_eq {α : Type} (r : α → α → Prop) [DecidableRel r] (a : α) :
    ∀ l : List α, insertBy (fun a b => decide (r a b)) a l = l.orderedInsert r a
  | [] => (List.orderedInsert_nil r a).symm
  | b :: l => by
    simp only [insertBy, decide_eq_true_eq, List.orderedInsert_cons, insertBy_eq r a l]

theorem sortBy_eq {α : Type} (r : α → α → Prop) [DecidableRel r] :
    ∀ l : List α, sortBy (fun a b => decide (r a b)) l = l.insertionSort r
  | [] => (List.insertionSort_nil (r := r)).symm
  | a :: l => by rw [sortBy, sortBy_eq r l, insertBy_eq, List.insertionSort_cons]

theorem legalPageSizeField_iff (field : Nat) :
    legalPageSizeField field = true ↔ field < 65536 ∧ LegalPageSize (pageSizeOfField field) := by
  unfold legalPageSizeField LegalPageSize pageSizeOfField
  by_cases one : field = 1
  · subst one
    simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, true_iff]
    exact ⟨by decide, 16, by decide, le_refl _, by decide⟩
  · simp only [one, ↓reduceIte, Bool.or_eq_true, beq_iff_eq, false_or, List.contains_iff_mem,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | h | h | h | h | h) <;> subst h
      · exact ⟨by decide, 9, by decide, by decide, by decide⟩
      · exact ⟨by decide, 10, by decide, by decide, by decide⟩
      · exact ⟨by decide, 11, by decide, by decide, by decide⟩
      · exact ⟨by decide, 12, by decide, by decide, by decide⟩
      · exact ⟨by decide, 13, by decide, by decide, by decide⟩
      · exact ⟨by decide, 14, by decide, by decide, by decide⟩
      · exact ⟨by decide, 15, by decide, by decide, by decide⟩
    · rintro ⟨small, k, low, high, rfl⟩
      interval_cases k <;> simp_all

theorem geometryOk_iff (header : Header) (fileLength : Nat) :
    header.geometryOk fileLength = true ↔ header.GeometryValid fileLength := by
  simp only [Header.geometryOk, Bool.and_eq_true, decide_eq_true_eq, legalPageSizeField_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨field, size⟩, usable⟩, nonempty⟩, limit⟩, inFile⟩
    exact ⟨field, size, usable, nonempty, limit, inFile⟩
  · rintro ⟨field, size, usable, nonempty, limit, inFile⟩
    exact ⟨⟨⟨⟨⟨field, size⟩, usable⟩, nonempty⟩, limit⟩, inFile⟩

/-- Cells ending before the next one starts. -/
private def Before (a b : Cell) : Prop := a.stop ≤ b.offset

private instance : Trans Before Before Before :=
  ⟨fun {a b c} ab bc => by unfold Before Cell.stop at *; omega⟩

private instance : Std.Total Cell.OffsetLE := ⟨fun a b => by unfold Cell.OffsetLE; omega⟩
private instance : IsTrans Cell Cell.OffsetLE := ⟨fun a b c => by unfold Cell.OffsetLE; omega⟩

theorem cellsDisjointOk_iff (cells : List Cell) (sized : ∀ cell ∈ cells, 0 < cell.size) :
    cellsDisjointOk cells = true ↔ cells.Pairwise Cell.Disjoint := by
  have perm := List.perm_insertionSort Cell.OffsetLE cells
  have symm : ∀ {a b : Cell}, Cell.Disjoint a b → Cell.Disjoint b a := fun h => h.symm
  unfold cellsDisjointOk
  rw [sortBy_eq, adjacentOk_iff, ← perm.pairwise_iff symm]
  simp only [decide_eq_true_eq]
  constructor
  · intro chain
    have : (cells.insertionSort Cell.OffsetLE).Pairwise Before := List.isChain_iff_pairwise.mp chain
    exact this.imp Or.inl
  · intro disjoint
    have sorted := List.pairwise_insertionSort Cell.OffsetLE cells
    have before : (cells.insertionSort Cell.OffsetLE).Pairwise Before := by
      refine (disjoint.and sorted).imp_of_mem ?_
      intro a b _ memb ⟨apart, ordered⟩
      have := sized b ((List.mem_insertionSort Cell.OffsetLE).mp memb)
      unfold Cell.OffsetLE at ordered
      unfold Before; unfold Cell.Disjoint Cell.stop at apart; unfold Cell.stop; omega
    exact before.isChain

theorem ownershipOk_iff (pageCount : Nat) (roots : List Nat) :
    ownershipOk pageCount roots = true ↔ Ownership pageCount roots := by
  have perm := List.perm_insertionSort (· ≤ ·) (1 :: roots)
  unfold ownershipOk Ownership
  rw [sortBy_eq, beq_iff_eq]
  constructor
  · intro sorted
    exact perm.symm.trans (sorted ▸ List.Perm.refl _)
  · intro owned
    refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) ?_ ?_ ?_ (perm.trans owned)
    · intro a b _ _ ab ba; omega
    · exact List.pairwise_insertionSort (· ≤ ·) _
    · exact (List.pairwise_lt_range' (s := 1) (n := pageCount)).imp le_of_lt

theorem layoutOk_iff (usable number : Nat) (leaf : Leaf) :
    leaf.layoutOk usable number = true ↔ leaf.Layout usable number := by
  simp only [Leaf.layoutOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    adjacentOk_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨pointers, content⟩, minimal⟩, inside⟩, disjoint⟩, fragments⟩, keyed⟩, records⟩,
      rowids⟩
    refine ⟨pointers, content, minimal, inside,
      (cellsDisjointOk_iff _ (fun c m => by have := minimal c m; omega)).mp disjoint,
      fragments, keyed, records, List.isChain_iff_pairwise.mp rowids⟩
  · rintro ⟨pointers, content, minimal, inside, disjoint, fragments, keyed, records, rowids⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨pointers, content⟩, minimal⟩, inside⟩,
      (cellsDisjointOk_iff _ (fun c m => by have := minimal c m; omega)).mpr disjoint⟩,
      fragments⟩, keyed⟩, records⟩, rowids.isChain⟩

theorem pageOk_iff (policy : Policy) (header : Header) (number : Nat) (page : Page) :
    pageOk policy header number page = true ↔ PageValid policy header number page := by
  cases page with
  | leaf leaf =>
    simp only [pageOk, PageValid, Bool.and_eq_true, decide_eq_true_eq, layoutOk_iff]
    exact ⟨fun ⟨⟨l, r⟩, u⟩ => ⟨l, r, u⟩, fun ⟨l, r, u⟩ => ⟨⟨l, r⟩, u⟩⟩
  | _ => simp [pageOk, PageValid]

end Silmaril.Proofs.Formats.Sqlite.Integrity
