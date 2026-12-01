module

public import Silmaril.Formats.Linux.Pagemap.IndexDefs
import Init.Omega
import Init.Data.List.Nat.TakeDrop

public section

namespace Silmaril.Proofs.Formats.Linux.Pagemap

open Silmaril.Formats.Linux.Pagemap

universe u v
variable {α : Type u} {β : Type v}

theorem mem_sparseEntries (table : ListTable α) (present : α → Option β)
    (key : Nat) (value : β) :
    (key, value) ∈ table.sparseEntries present ↔ (table.lookup key).bind present = some value := by
  simp only [ListTable.sparseEntries, List.mem_filterMap, Prod.exists,
    List.mk_mem_zipIdx_iff_le_and_getElem?_sub, ListTable.lookup]
  by_cases h : table.first ≤ key
  · simp only [ite_eq_left h, Option.bind_eq_some_iff, Option.map_eq_some_iff]
    constructor
    · rintro ⟨record, k, ⟨_, found⟩, projected⟩
      obtain ⟨result, presentEq, eq⟩ := projected
      cases eq
      exact ⟨record, found, presentEq⟩
    · rintro ⟨record, found, presentEq⟩
      exact ⟨record, key, ⟨h, found⟩, value, presentEq, rfl⟩
  · simp [h]

private theorem halves_fit {fuel count : Nat} (h : count < 2 ^ (fuel + 1)) :
    count / 2 < 2 ^ fuel ∧ count - count / 2 - 1 < 2 ^ fuel := by
  rw [Nat.pow_succ] at h
  have := Nat.two_pow_pos fuel
  omega

private theorem build_lookup (table : ArrayTable α) (fuel start count key : Nat)
    (capacity : count < 2 ^ fuel) (bounds : start + count ≤ table.records.size) :
    (RecordTree.build table fuel start count).lookup key =
      if table.first + start ≤ key ∧ key < table.first + start + count then
        table.records[key - table.first]?
      else none := by
  induction fuel generalizing start count with
  | zero =>
    have : count = 0 := by simpa using capacity
    subst count
    simp [RecordTree.build, RecordTree.lookup] <;> omega
  | succ fuel ih =>
    by_cases empty : count = 0
    · subst count
      simp [RecordTree.build, RecordTree.lookup] <;> omega
    have midBound : start + count / 2 < table.records.size := by omega
    have left := ih start (count / 2) (halves_fit capacity).1 (by omega)
    have right := ih (start + count / 2 + 1) (count - count / 2 - 1)
      (halves_fit capacity).2 (by omega)
    simp only [RecordTree.build, ite_eq_right empty, Array.getElem?_eq_getElem midBound, RecordTree.lookup]
    by_cases lt : key < table.first + (start + count / 2)
    · rw [ite_eq_left lt, left]
      by_cases lower : table.first + start ≤ key <;> simp [lower, show key < table.first + start + count by omega,
        show key < table.first + start + count / 2 by omega]
    rw [ite_eq_right lt]
    by_cases gt : table.first + (start + count / 2) < key
    · rw [ite_eq_left gt, right]
      have endpoint : table.first + (start + count / 2 + 1) + (count - count / 2 - 1) =
          table.first + start + count := by omega
      simp [endpoint, show table.first + (start + count / 2 + 1) ≤ key by omega,
        show table.first + start ≤ key by omega]
    have same : key = table.first + (start + count / 2) := by omega
    subst key
    rw [ite_eq_right gt, ite_eq_left (by omega), Nat.add_sub_cancel_left, Array.getElem?_eq_getElem midBound]

private theorem build_collect (table : ArrayTable α) (fuel start count : Nat) (rest : List α)
    (capacity : count < 2 ^ fuel) (bounds : start + count ≤ table.records.size) :
    TreeTable.toList.collect (RecordTree.build table fuel start count) rest =
      (table.records.toList.drop start).take count ++ rest := by
  induction fuel generalizing start count rest with
  | zero =>
    have : count = 0 := by simpa using capacity
    subst count
    simp [RecordTree.build, TreeTable.toList.collect]
  | succ fuel ih =>
    by_cases empty : count = 0
    · subst count
      simp [RecordTree.build, TreeTable.toList.collect]
    have midBound : start + count / 2 < table.records.size := by omega
    simp only [RecordTree.build, ite_eq_right empty, Array.getElem?_eq_getElem midBound, TreeTable.toList.collect]
    rw [ih _ _ _ (halves_fit capacity).2 (by omega), ih _ _ _ (halves_fit capacity).1 (by omega)]
    have take_split : (table.records.toList.drop start).take count =
        (table.records.toList.drop start).take (count / 2) ++
        ((table.records.toList.drop start).drop (count / 2)).take (1 + (count - count / 2 - 1)) := by
      rw [← List.take_add]
      congr 1
      omega
    rw [take_split]
    rw [List.drop_drop, List.drop_eq_getElem_cons (i := start + count / 2) (by simpa using midBound), Nat.one_add,
      List.take_succ_cons, List.append_assoc, List.cons_append, Array.getElem_toList]

private theorem build_height (table : ArrayTable α) (fuel start count : Nat) :
    (RecordTree.build table fuel start count).height ≤ fuel := by
  induction fuel generalizing start count with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    simp only [RecordTree.build]
    split
    · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (Nat.max_le.mpr ⟨ih _ _, ih _ _⟩)

private theorem log2_capacity (n : Nat) : n < 2 ^ (n.log2 + 1) := by
  by_cases empty : n = 0
  · subst n
    exact Nat.two_pow_pos _
  · exact (Nat.log2_lt empty).mp (Nat.lt_succ_self _)

theorem lookup_ofArray (table : ArrayTable α) (key : Nat) :
    (TreeTable.ofArray table).lookup key = table.lookup key := by
  change (RecordTree.build table (table.records.size.log2 + 1) 0 table.records.size).lookup key =
    table.lookup key
  rw [build_lookup table _ 0 _ key (log2_capacity _) (by simp)]
  unfold ArrayTable.lookup
  simp only [Nat.add_zero]
  by_cases h : table.first ≤ key
  · have bound : key < table.first + table.records.size ↔ key - table.first < table.records.size :=
      ⟨fun _ => by omega, fun _ => by omega⟩
    rw [ite_eq_left h]
    simp only [h, true_and, bound]
    split
    · rfl
    · exact (Array.getElem?_eq_none (by omega)).symm
  · simp [h]

theorem toList_ofArray (table : ArrayTable α) :
    (TreeTable.ofArray table).toList = table.toList := by
  change ListTable.mk table.first
    (TreeTable.toList.collect (RecordTree.build table (table.records.size.log2 + 1) 0 table.records.size) []) =
      ⟨table.first, table.records.toList⟩
  rw [build_collect table _ 0 _ [] (log2_capacity _) (by simp)]
  simp [List.take_of_length_le]

theorem height_ofArray (table : ArrayTable α) :
    (TreeTable.ofArray table).tree.height ≤ table.records.size.log2 + 1 :=
  build_height _ _ _ _

end Silmaril.Proofs.Formats.Linux.Pagemap
