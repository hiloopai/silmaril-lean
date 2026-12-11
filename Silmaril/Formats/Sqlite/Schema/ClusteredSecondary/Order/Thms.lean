module

public import Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Order.Defs
public import Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Correspondence.Thms
import Silmaril.Proofs.Formats.Sqlite.Schema.ClusteredSecondary.Order

public section
namespace Silmaril.Formats.Sqlite.Schema.ClusteredSecondary

/-- A comparison tie on supported complete records is exact tuple equality. -/
theorem entryOf_inj {xs ys : List Value} {k : Integrity.Key}
    (hx : Integrity.entryOf xs = some k) (hy : Integrity.entryOf ys = some k) : xs = ys :=
  Proofs.Formats.Sqlite.Schema.ClusteredSecondary.Order.entry_inj hx hy

namespace Binding

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits}
  {s : Integrity.WholeImage.Snapshot file limits} (b : Binding s)

theorem binary_asc :
    ∀ k ∈ b.plan.fields, k.collation = "binary" ∧ k.direction = .asc := by
  have h := b.spec.layout b.owner.names
  rw [plan, SQLite.Relational.Resolved.SecondaryLocator.Plan.fields, h.1, h.2.1]
  cases b.spec.shape <;> simp [Shape.key, SQLite.Relational.Key.columns, Clustered.primary]

theorem projectedKey_spec (r : Clustered.Row) :
    Integrity.entryOf (b.project r) = some (b.projectedKey r) :=
  Proofs.Formats.Sqlite.Schema.ClusteredSecondary.Order.projected b r

theorem projectedKey_eq (r t : Clustered.Row) :
    b.projectedKey r = b.projectedKey t ↔ b.project r = b.project t :=
  Proofs.Formats.Sqlite.Schema.ClusteredSecondary.Order.ties b r t

/-- Both projections preserve every ordinal, including interior records. -/
theorem orderKeys_iff (keys : List Integrity.Key) :
    b.orderKeys? = some keys ↔ ∃ tuples,
      List.Forall₂ (fun e xs => b.tuple? e = some xs) b.secondary.tree.assembly.entries tuples ∧
      List.Forall₂ (fun xs k => Integrity.entryOf xs = some k) tuples keys := by
  simp [orderKeys?, Option.bind_eq_some_iff, tuples_iff, List.mapM_eq_some_iff_forall₂]

theorem ordered_none :
    b.ordered? = none ↔ b.orderKeys? = none := by simp [ordered?]

theorem ordered_iff :
    b.ordered? = some true ↔ ∃ keys, b.orderKeys? = some keys ∧ keys.Pairwise (· < ·) :=
  Proofs.Formats.Sqlite.Schema.ClusteredSecondary.Order.ordered_iff b

theorem unordered_iff :
    b.ordered? = some false ↔ ∃ keys, b.orderKeys? = some keys ∧ ¬ keys.Pairwise (· < ·) := by
  cases h : b.orderKeys? <;> simp [ordered?, h, ← Bool.not_eq_true, Integrity.adjacentOk_iff,
    List.isChain_iff_pairwise]

/-- Distinct complete projections are the exact additional condition for
strict order. Owner order and PK uniqueness are independent. -/
theorem sorted_iff (rows : List Clustered.Row) (owner : b.owner.rows? = some rows) :
    b.corresponds? = some true ∧ b.ordered? = some true ↔
      (rows.map b.project).Nodup ∧ b.tuples? = some (b.sortedProjection rows) :=
  Proofs.Formats.Sqlite.Schema.ClusteredSecondary.Order.sorted_iff b rows owner

/-- Independent PK uniqueness suffices, even when the declared prefix ties. -/
theorem sorted_of_unique_iff (rows : List Clustered.Row) (owner : b.owner.rows? = some rows)
    (unique : Clustered.UniqueKeys rows) :
    b.corresponds? = some true ∧ b.ordered? = some true ↔
      b.tuples? = some (b.sortedProjection rows) := by
  rw [b.sorted_iff rows owner]
  exact and_iff_right (b.projected_nodup rows unique)

end Binding
end Silmaril.Formats.Sqlite.Schema.ClusteredSecondary
