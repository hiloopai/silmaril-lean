module

public import Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Correspondence.Defs
public import Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Thms
import Mathlib.Data.List.Perm.Basic
import Silmaril.Proofs.Formats.Sqlite.Schema.ClusteredSecondary.Correspondence

public section
namespace Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Binding

open BTree.Wire.Tree (Entry Limits)
variable {file : Bytes} {limits : Limits} {s : Integrity.WholeImage.Snapshot file limits}
  (b : Binding s) (rows : List Clustered.Row) (actual : List (List Value))

theorem tuple_iff (e : Entry) (xs : List Value) :
    b.tuple? e = some xs ↔ decodeTuple? e = some xs ∧ xs.length = b.plan.fields.length := by
  simp [tuple?, Option.bind_eq_some_iff, guard]

/-- Every entry is retained at its traversal ordinal. See also Owner.rows_iff. -/
theorem tuples_iff :
    b.tuples? = some actual ↔ List.Forall₂ (fun e xs => b.tuple? e = some xs)
      b.secondary.tree.assembly.entries actual :=
  List.mapM_eq_some_iff_forall₂

theorem corresponds_none :
    b.corresponds? = none ↔ b.owner.rows? = none ∨ b.tuples? = none := by
  unfold corresponds?
  cases b.owner.rows? <;> cases b.tuples? <;> simp

theorem corresponds_iff :
    b.corresponds? = some true ↔ ∃ rows actual,
      b.owner.rows? = some rows ∧ b.tuples? = some actual ∧ actual.Perm (rows.map b.project) := by
  simp [corresponds?, Option.bind_eq_some_iff, exists_and_left]

theorem mismatch_iff :
    b.corresponds? = some false ↔ ∃ rows actual,
      b.owner.rows? = some rows ∧ b.tuples? = some actual ∧ ¬ actual.Perm (rows.map b.project) := by
  simp [corresponds?, Option.bind_eq_some_iff, exists_and_left]

/-- A mismatch always has a complete tuple with a deficit or surplus. -/
theorem mismatch_witness :
    ¬ actual.Perm (rows.map b.project) ↔
      ∃ xs, actual.count xs ≠ (rows.map b.project).count xs := by
  rw [List.perm_iff_count, not_forall]

/-- Equal totals and enough copies of each expected tuple suffice, even
with duplicate primary keys. This is a finite, one-sided check. -/
theorem aggregate_iff :
    actual.Perm (rows.map b.project) ↔ actual.length = rows.length ∧
      ∀ xs ∈ rows.map b.project, (rows.map b.project).count xs ≤ actual.count xs :=
  Proofs.Formats.Sqlite.Schema.ClusteredSecondary.aggregate_iff b rows actual

theorem projected_nodup (unique : Clustered.UniqueKeys rows) :
    (rows.map b.project).Nodup :=
  Proofs.Formats.Sqlite.Schema.ClusteredSecondary.projected_nodup b rows unique

/-- With unique owner keys, per-row membership replaces counting copies. -/
theorem membership_iff (unique : Clustered.UniqueKeys rows) :
    actual.Perm (rows.map b.project) ↔
      actual.length = rows.length ∧ ∀ r ∈ rows, b.project r ∈ actual :=
  Proofs.Formats.Sqlite.Schema.ClusteredSecondary.membership_iff b rows actual unique

/-- Pair each actual occurrence with a distinct owner-row occurrence.
Only the pairing is reordered. Both traversals remain available unchanged. -/
theorem pairing_iff :
    actual.Perm (rows.map b.project) ↔
      ∃ paired : List Clustered.Row, actual = paired.map b.project ∧ paired.Perm rows := by
  exact iff_of_eq (congrFun (congrFun (List.eq_map_comp_perm b.project).symm actual) rows)

/-- Under correspondence each actual tuple has a whole-row witness and
recovers that row's key in primary order, independently of traversal order. -/
theorem actual_row (h : actual.Perm (rows.map b.project))
    {xs : List Value} (hx : xs ∈ actual) :
    ∃ r ∈ rows, xs = b.project r ∧ (b.plan.gather? xs).bind Integrity.entryOf = some r.key := by
  obtain ⟨r, hr, he⟩ := List.mem_map.mp (h.subset hx)
  exact ⟨r, hr, he.symm, by rw [b.recover_pk xs r he.symm, r.reconstruction.2.2.2]⟩

end Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Binding
