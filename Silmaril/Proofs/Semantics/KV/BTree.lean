module

public import Silmaril.Semantics.KV.BTree.Defs

/-! # Proof: B-tree lookup correspondence for the KV abstraction

Proves that `BTree.Tree.lookup?` on a valid tree agrees with the logical
contents defined as `List.lookup` on the flattened entry list. This is the
core correctness result connecting the B-tree representation to the typed
KV abstraction.

The existing `Tree.lookup_eq_orderedMap` theorem in `Silmaril.Semantics.BTree.Thms`
already establishes `tree.lookup? key = (tree.toOrderedMap ok).lookup? key`
for valid trees. We re-export this as a lookup correspondence in the KV
framework, and additionally prove range-scan correctness for the flattened
entry list.
-/

public section

namespace Silmaril.Proofs.Semantics.KV.BTree

open Silmaril.Semantics.BTree
open Silmaril.Semantics.KV
open Silmaril.Semantics.KV.BTree
open Silmaril.Semantics.OrderedMap

variable {Key Value : Type} [LinearOrder Key]

/-- Lookup in a valid tree equals the contents function. -/
theorem lookup_eq_contents {tree : Tree Key Value} (ok : tree.Valid) (key : Key) :
    tree.lookup? key = contents ⟨tree, ok⟩ key := by
  exact Node.lookup_eq_entries ok key

/-- Filtered entries preserve the ordering of the original entries. -/
theorem entriesInRange_ordered {tree : Tree Key Value} (ok : tree.Valid)
    (lower upper : Option Key) :
    (entriesInRange tree lower upper).Pairwise
      (fun l r => l.1 < r.1) := by
  exact List.Pairwise.filter _ (Node.entries_ordered ok)

/-- Every entry in the filtered list is in the original entries. -/
theorem entriesInRange_mem {tree : Tree Key Value} {lower upper : Option Key}
    {entry : Key × Value} (hmem : entry ∈ entriesInRange tree lower upper) :
    entry ∈ tree.entries :=
  (List.mem_filter.mp hmem).1

/-- Every entry in the filtered list is in range. -/
theorem entriesInRange_inRange {tree : Tree Key Value}
    {lower upper : Option Key} {entry : Key × Value}
    (hmem : entry ∈ entriesInRange tree lower upper) :
    (∀ bound, lower = some bound → bound < entry.1) ∧
    (∀ bound, upper = some bound → entry.1 ≤ bound) := by
  have hf := (List.mem_filter.mp hmem).2
  simp only [Bool.and_eq_true] at hf
  constructor
  · intro bound hb
    have := hf.1
    rw [hb] at this
    exact of_decide_eq_true this
  · intro bound hb
    have := hf.2
    rw [hb] at this
    exact of_decide_eq_true this

/-- Every in-range entry of the original tree is in the filtered list. -/
theorem entriesInRange_complete {tree : Tree Key Value}
    {lower upper : Option Key} {entry : Key × Value}
    (hmem : entry ∈ tree.entries)
    (hlo : ∀ bound, lower = some bound → bound < entry.1)
    (hhi : ∀ bound, upper = some bound → entry.1 ≤ bound) :
    entry ∈ entriesInRange tree lower upper := by
  apply List.mem_filter.mpr
  refine ⟨hmem, ?_⟩
  simp only [Bool.and_eq_true]
  constructor
  · cases lower with
    | none => rfl
    | some lo => exact decide_eq_true (hlo lo rfl)
  · cases upper with
    | none => rfl
    | some hi => exact decide_eq_true (hhi hi rfl)

/-- Soundness helper for `KVRange.scan_sound`: given an entry in the filtered
entries of a valid tree, its key maps to its value in the contents. -/
theorem scan_sound_contents {tree : Tree Key Value} (ok : tree.Valid)
    {lower upper : Option Key} {entry : Key × Value}
    (hmem : entry ∈ entriesInRange tree lower upper) :
    contents ⟨tree, ok⟩ entry.1 = some entry.2 := by
  have hmem_entries := entriesInRange_mem hmem
  exact (tree.toOrderedMap ok).lookup_eq_some_iff.mpr hmem_entries

/-- Completeness helper for `KVRange.scan_complete`: if a key maps to a value
in the contents and satisfies the bounds, the entry is in the filtered list. -/
theorem scan_complete_entry {tree : Tree Key Value} (ok : tree.Valid)
    {lower upper : Option Key} {k : Key} {v : Value}
    (hcontents : contents ⟨tree, ok⟩ k = some v)
    (hlo : ∀ bound, lower = some bound → bound < k)
    (hhi : ∀ bound, upper = some bound → k ≤ bound) :
    (k, v) ∈ entriesInRange tree lower upper := by
  apply entriesInRange_complete
  · exact (tree.toOrderedMap ok).lookup_eq_some_iff.mp hcontents
  · exact hlo
  · exact hhi

end Silmaril.Proofs.Semantics.KV.BTree
