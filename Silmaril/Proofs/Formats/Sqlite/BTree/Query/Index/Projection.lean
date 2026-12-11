module

public import Silmaril.Formats.Sqlite.BTree.Query.Assembly.Thms
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms
import Silmaril.Formats.Sqlite.Integrity.Physical.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.BTree.Query.Index

open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.BTree
open Silmaril.Formats.Sqlite.BTree.Query
open Integrity (Key IndexDef entryOf)
open Integrity.WholeImage

private theorem project {idx : IndexDef} {es : List Wire.Tree.Entry} {keys : List Key}
    (aligned : List.Forall₂ (fun e k => indexKey? idx e = some k) es keys) :
    ∃ rows, indexEntries? .utf8 es = some rows ∧
      rows.map entryOf = keys.map some ∧
      ∀ k ∈ keys, k.length = idx.columns.length + 1 ∧ k.getLast? ≠ some ⊥ := by
  induction aligned with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | @cons e k es keys h _ ih =>
    obtain ⟨rows, tail, projected, shape⟩ := ih
    cases e with
    | tableRow _ _ => cases h
    | tableSeparator _ => cases h
    | indexRecord bytes =>
      obtain ⟨fields, decoded, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨key, parsed, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, guardOk, eq⟩ := Option.bind_eq_some_iff.mp h
      cases eq
      refine ⟨fields.toList :: rows, ?_, ?_, ?_⟩
      · unfold indexEntries? at tail ⊢
        rw [List.mapM_cons, tail]
        simp [storageRow?, decoded]
      · simp [parsed, projected]
      · simp [guard, failure] at guardOk
        exact List.forall_mem_cons.mpr ⟨guardOk, shape⟩

theorem represents {a : Wire.Tree.Assembly} {idx : IndexDef} {data : Integrity.Report.IndexData}
    (read : indexData? a idx = some data)
    (cmp : Option Key → Option Key → Ordering)
    (ordered : ∀ x y : Key, x < y → cmp (some x) (some y) = .lt) :
    ∃ records, RepresentsIndex .utf8 a entryOf cmp records ∧
      records.map entryOf = data.entries.map some ∧
      ∀ k ∈ data.entries, k.length = idx.columns.length + 1 ∧ k.getLast? ≠ some ⊥ := by
  obtain ⟨rows, decoded, projected, shape⟩ := project (index_projection read)
  unfold indexData? at read
  split at read
  · contradiction
  next family =>
    split at read
    · contradiction
    next keys _ =>
      split at read
      · rename_i adj
        cases Option.some.inj read
        have strict : keys.Pairwise (· < ·) := by
          simpa [Integrity.adjacentOk_iff, List.isChain_iff_pairwise] using adj
        refine ⟨rows, ⟨by simpa using family, decoded, ?_⟩, projected, shape⟩
        have pairs : (keys.map some).Pairwise (fun a b => cmp a b = .lt) :=
          List.pairwise_map.mpr (strict.imp (fun h => ordered _ _ h))
        rw [← projected] at pairs
        exact List.pairwise_map.mp pairs
      · contradiction

end Silmaril.Proofs.Formats.Sqlite.BTree.Query.Index
