module

public import Silmaril.Formats.Sqlite.BTree.Query.Assembly.Defs
import Silmaril.Semantics.BTree.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.BTree.Query.Assembly

open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.BTree
open Silmaril.Formats.Sqlite.BTree.Query

theorem lookup_payload {encoding : File.TextEncoding} {entries : List Wire.Tree.Entry}
    {rows : List (Int × List Value)} (h : tableEntries? encoding entries = some rows) (key : Int) :
    Abstract.lookupList key rows = (tablePayload? key entries).bind (storageRow? encoding) := by
  induction entries generalizing rows with
  | nil => cases h; rfl
  | cons entry rest ih =>
    cases entry with
    | indexRecord _ => cases h
    | tableSeparator _ => exact ih h
    | tableRow id payload =>
      obtain ⟨row, decoded, tail⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rs, parsed, eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      by_cases same : id.toInt = key
      · simp [Abstract.lookupList, tablePayload?, same, decoded]
      · simpa [Abstract.lookupList, tablePayload?, same] using ih parsed

private theorem lookup_eq (key : Int) (rows : List (Int × List Value)) :
    Abstract.lookupList key rows = rows.lookup key := by
  induction rows with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨k, v⟩ := entry
    by_cases h : k = key
    · simp [List.lookup, Abstract.lookupList, h]
    · simp [List.lookup, Abstract.lookupList, h, beq_eq_false_iff_ne.mpr (Ne.symm h), ih]

theorem lookup_tree {tree : Silmaril.Semantics.BTree.Tree Int (List Value)}
    (valid : tree.Valid) (key : Int) :
    Abstract.lookupList key tree.entries = tree.lookup? key := by
  rw [lookup_eq]
  exact (Silmaril.Semantics.BTree.Node.lookup_eq_entries valid key).symm

theorem indexEntries?_slots {encoding : File.TextEncoding} {entries : List Wire.Tree.Entry}
    {records : List (List Value)} (h : indexEntries? encoding entries = some records) :
    records.length = entries.length ∧ ∀ (i : Nat) row, records[i]? = some row →
      ∃ bytes, entries[i]? = some (.indexRecord bytes) ∧ storageRow? encoding bytes = some row := by
  induction entries generalizing records with
  | nil => cases h; simp
  | cons entry entries ih =>
    simp only [indexEntries?, List.mapM_cons] at h
    obtain ⟨row, decoded, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs, parsed, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨count, slots⟩ := ih parsed
    refine ⟨by simp [count], ?_⟩
    intro i value found
    cases i with
    | succ i => exact slots i value found
    | zero =>
      cases found
      cases entry with
      | indexRecord bytes => exact ⟨bytes, rfl, decoded⟩
      | tableSeparator _ => cases decoded
      | tableRow _ _ => cases decoded

end Silmaril.Proofs.Formats.Sqlite.BTree.Query.Assembly
