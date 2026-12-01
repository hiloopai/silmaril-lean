module

public import Silmaril.Formats.Linux.Pagemap.IndexDefs
import Silmaril.Proofs.Formats.Linux.Pagemap.Index

public section

namespace Silmaril.Formats.Linux.Pagemap

universe u v
variable {α : Type u} {β : Type v}

theorem ListTable.mem_sparseEntries (table : ListTable α) (present : α → Option β)
    (key : Nat) (value : β) :
    (key, value) ∈ table.sparseEntries present ↔ (table.lookup key).bind present = some value :=
  Proofs.Formats.Linux.Pagemap.mem_sparseEntries table present key value

@[simp] theorem ArrayTable.toList_ofList (table : ListTable α) : (ArrayTable.ofList table).toList = table := by
  cases table
  simp [ArrayTable.ofList, ArrayTable.toList]

@[simp] theorem ArrayTable.ofList_toList (table : ArrayTable α) : ArrayTable.ofList table.toList = table := by
  cases table
  simp [ArrayTable.ofList, ArrayTable.toList]

@[simp] theorem ArrayTable.lookup_toList (table : ArrayTable α) (key : Nat) :
    table.toList.lookup key = table.lookup key := by
  simp [ArrayTable.toList, ListTable.lookup, ArrayTable.lookup]

@[simp] theorem ArrayTable.lookup_ofList (table : ListTable α) (key : Nat) :
    (ArrayTable.ofList table).lookup key = table.lookup key := by
  rw [← ArrayTable.lookup_toList, ArrayTable.toList_ofList]

@[simp] theorem TreeTable.lookup_ofArray (table : ArrayTable α) (key : Nat) :
    (TreeTable.ofArray table).lookup key = table.lookup key :=
  Proofs.Formats.Linux.Pagemap.lookup_ofArray table key

@[simp] theorem TreeTable.toList_ofArray (table : ArrayTable α) :
    (TreeTable.ofArray table).toList = table.toList :=
  Proofs.Formats.Linux.Pagemap.toList_ofArray table

@[simp] theorem TreeTable.lookup_ofList (table : ListTable α) (key : Nat) :
    (TreeTable.ofList table).lookup key = table.lookup key := by
  simp [ofList]

@[simp] theorem TreeTable.toList_ofList (table : ListTable α) : (TreeTable.ofList table).toList = table := by
  simp [ofList]

/-- A lookup follows one path and visits at most this many record nodes. -/
theorem TreeTable.height_ofArray (table : ArrayTable α) :
    (TreeTable.ofArray table).tree.height ≤ table.records.size.log2 + 1 :=
  Proofs.Formats.Linux.Pagemap.height_ofArray table

@[simp] theorem TreeTable.optionMap_ofArray (table : ArrayTable α) (present : α → Option β) (key : Nat) :
    (TreeTable.ofArray table).optionMap present key = table.optionMap present key := by
  simp [TreeTable.optionMap, ArrayTable.optionMap]

theorem ArrayTable.mem_sparseEntries (table : ArrayTable α) (present : α → Option β)
    (key : Nat) (value : β) :
    (key, value) ∈ table.toList.sparseEntries present ↔ table.optionMap present key = some value := by
  rw [ListTable.mem_sparseEntries, ArrayTable.lookup_toList, ArrayTable.optionMap]

theorem TreeTable.mem_sparseEntries (table : ArrayTable α) (present : α → Option β)
    (key : Nat) (value : β) :
    (key, value) ∈ (TreeTable.ofArray table).toList.sparseEntries present ↔
      (TreeTable.ofArray table).optionMap present key = some value := by
  rw [TreeTable.toList_ofArray, TreeTable.optionMap_ofArray, ArrayTable.mem_sparseEntries]

end Silmaril.Formats.Linux.Pagemap
