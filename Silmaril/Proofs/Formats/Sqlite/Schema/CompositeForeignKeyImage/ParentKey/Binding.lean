module

public import Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage.ParentKey.Defs
import Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage.Thms
import Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.ParentKey.Thms

public section

namespace Silmaril.Proofs.Formats.Sqlite.Schema.CompositeForeignKeyImage.ParentKey

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage
open Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage.ParentKey
open Integrity.WholeImage (Snapshot rootOf?)
open Silmaril.SQLite.Relational Silmaril.SQLite.Relational.ForeignKey IntegerWrites

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : Snapshot file limits}

private theorem wf (p : Bool) : (table p).WF := by
  refine ⟨?_, fun _ => trivial, ⟨0, rfl⟩, ⟨fun _ => 0, fun _ => .supplied _⟩, .hidden⟩
  cases p <;> decide +kernel

private def witness (rev : Bool) : Binding.KeyBinding (table false) (table true) :=
  ⟨(Composite.pairs rev).map (fun ij => (ij.1, ⟨ij.2, "binary", .asc⟩)), constraintIndex.key⟩

private theorem binds (rev : Bool) :
    Binding.bindWithKey? Composite.child (table false) (table true)
      (Composite.fk rev).child (some (Composite.fk rev).parentColumns) = some (witness rev) := by
  cases rev <;> rfl

theorem sole_index (k : Catalog s) : ∃ w, Backing k w := by
  obtain ⟨parsed, _, trees⟩ := k.provenance
  obtain ⟨root, attached⟩ := trees k.idx (by simp)
  refine ⟨witness k.rev, {
    child := k.child
    parent := k.parent
    target := rfl
    binds := binds k.rev
    valid := Binding.bindWithKey_sound _ _ _ _ _ (wf false) (wf true) (binds k.rev)
    pairs := by cases k.rev <;> rfl
    slots := by cases k.rev <;> rfl
    lookup := by intro v; cases k.rev <;> rfl
    candidates := rfl
    indexes := rfl
    key := rfl
    descriptor := ?_
    record := ?_
    onlyIndex := ?_
    parsed := parsed
    attached := attached }⟩
  · have name : constraintIndex.name (table true).name = "sqlite_autoindex_p_1" := by
      change "sqlite_autoindex_" ++ "p" ++ "_" ++ toString (1 : Nat) = _
      rw [Nat.toString_eq_repr, Nat.repr_of_lt (by decide : 1 < 10), Nat.digitChar_eq_one.mpr rfl]
      apply String.toList_injective
      simp only [String.toList_append, String.toList_singleton]
      decide +kernel
    rw [name]
    rfl
  · let r := Int64.ofNat k.idx.2.assembly.root
    have fields : k.idx.1.record =
        [.text "index", .text "sqlite_autoindex_p_1", .text "p", .integer r, .null] := by
      unfold Integrity.Cell.record
      rw [k.index.1]
      rfl
    by_cases pos : 1 < r.toInt
    · refine ⟨r, pos, ?_, fields⟩
      simpa [rootOf?, fields, guard, Integrity.Value.isText, pos] using root
    · simp [rootOf?, fields, guard, Integrity.Value.isText, pos] at root
  · intro obj
    constructor
    · rintro ⟨mem, family⟩
      have which := k.complete.mem_iff.mp mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at which
      rcases which with rfl | rfl | rfl
      · simp [k.child.2.1] at family
      · simp [k.parent.2.1] at family
      · rfl
    · rintro rfl
      exact ⟨k.complete.mem_iff.mpr (by simp), k.index.2⟩

theorem wrong_parent_sql {sql : String}
    (present : some ("p", some sql) ∈ (s.forest.objects.map Prod.fst).map source?)
    (different : sql ≠ parentSQL) : inspect? s = none := by
  cases inspect? s with
  | none => rfl
  | some b =>
    have h := (b.catalog.coverage s.forest.complete).2.mem_iff.mp present
    simp [sources, autoindex, different] at h

end Silmaril.Proofs.Formats.Sqlite.Schema.CompositeForeignKeyImage.ParentKey
