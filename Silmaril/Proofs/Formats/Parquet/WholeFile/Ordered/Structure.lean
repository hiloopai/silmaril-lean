module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Defs
import Silmaril.Formats.Parquet.FlatColumn.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered

open Silmaril.Relational
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.Int32ByteArrayGroup
open Silmaril.Formats.Parquet.WholeFile
open Silmaril.Formats.Parquet.WholeFile.Ordered

variable {limits : Limits} {bytes : Silmaril.Formats.Bytes} {table : Scan.Observation String Value}

theorem schema_length (derivation : Derivation limits bytes table) :
    derivation.snapshot.metadata.schema.length = table.schema.width + 1 := by
  rw [derivation.shape, List.length_cons, derivation.coverage]

theorem leaf_at (derivation : Derivation limits bytes table) (i : Fin table.schema.width) :
    derivation.snapshot.metadata.schema[i.val + 1]? = some (derivation.bindings i).leaf ∧
      (derivation.bindings i).leaf.name = (table.schema.kind i).1 ∧
      (derivation.bindings i).leaf.physicalType = some (table.schema.kind i).2.physical ∧
      (derivation.bindings i).leaf.repetition = some (table.schema.kind i).2.layout.repetition := by
  have leaf := FlatColumn.binding_leaf (derivation.bindings i)
  unfold FlatColumn.Binding.leafOrdinal at leaf
  rw [derivation.positions i] at leaf
  exact leaf

theorem toRows_length {n : Nat} {Kind' : Type} {kind : Fin n → Kind'} {Cell : Kind' → Type}
    (columns : AlignedColumns kind Cell) : columns.toRows.length = columns.rowCount := by
  simp [AlignedColumns.toRows]

theorem toRows_cell {n : Nat} {Kind' : Type} {kind : Fin n → Kind'} {Cell : Kind' → Type}
    (columns : AlignedColumns kind Cell) (row : Nat) (bound : row < columns.toRows.length)
    (i : Fin n) :
    columns.toRows[row] i =
      (columns.values i)[row]'(by rw [columns.length_eq i, ← toRows_length columns]; exact bound) := by
  have key := List.getElem_ofFn (f := fun (r : Fin columns.rowCount) (i : Fin n) =>
    (columns.values i).get (r.cast (columns.length_eq i).symm)) bound
  exact (congrFun key i).trans (by simp)

theorem rowCount (derivation : Derivation limits bytes table) :
    table.rowCount = (derivation.groups.map AlignedColumns.rowCount).sum := by
  unfold Scan.Observation.rowCount
  rw [derivation.rows, List.length_flatten, List.map_map]
  congr 1
  exact List.map_congr_left fun columns _ => toRows_length columns

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered
