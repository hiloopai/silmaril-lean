module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Structure
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Inclusion

/-! Coverage, leaf order and row order of the ordered relation, and inclusion of
the fixed `[INT32, BYTE_ARRAY]` profile. -/

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered

open Silmaril.Relational
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.Int32ByteArrayGroup

variable {limits : Limits} {bytes : Silmaril.Formats.Bytes} {table : Scan.Observation String Value}

/-- The checked footer schema is the root followed by exactly one leaf per
observed position. -/
theorem schema_length (derivation : Derivation limits bytes table) :
    derivation.snapshot.metadata.schema.length = table.schema.width + 1 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.schema_length derivation

/-- Position `i` is footer leaf `i`, with the position's name, physical type and
nullability. -/
theorem leaf_at (derivation : Derivation limits bytes table) (i : Fin table.schema.width) :
    derivation.snapshot.metadata.schema[i.val + 1]? = some (derivation.bindings i).leaf ∧
      (derivation.bindings i).leaf.name = (table.schema.kind i).1 ∧
      (derivation.bindings i).leaf.physicalType = some (table.schema.kind i).2.physical ∧
      (derivation.bindings i).leaf.repetition = some (table.schema.kind i).2.layout.repetition :=
  Proofs.Formats.Parquet.WholeFile.Ordered.leaf_at derivation i

/-- Distinct positions bind distinct footer leaves. -/
theorem positions_injective (derivation : Derivation limits bytes table) {i j : Fin table.schema.width}
    (same : (derivation.bindings i).columnOrdinal = (derivation.bindings j).columnOrdinal) : i = j :=
  Fin.ext ((derivation.positions i).symm.trans (same.trans (derivation.positions j)))

/-- Row `row` of an aligned group carries slot `row` of every column. -/
theorem toRows_cell {n : Nat} {Kind' : Type} {kind : Fin n → Kind'} {Cell : Kind' → Type}
    (columns : AlignedColumns kind Cell) (row : Nat) (bound : row < columns.toRows.length)
    (i : Fin n) :
    columns.toRows[row] i =
      (columns.values i)[row]'(by
        rw [columns.length_eq i, ← Proofs.Formats.Parquet.WholeFile.Ordered.toRows_length columns]
        exact bound) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.toRows_cell columns row bound i

/-- The observed row count is the sum of the footer group row counts. -/
theorem rowCount (derivation : Derivation limits bytes table) :
    table.rowCount = (derivation.groups.map AlignedColumns.rowCount).sum :=
  Proofs.Formats.Parquet.WholeFile.Ordered.rowCount derivation

/-- A table whose width differs from the file's leaf count is not admitted:
no leaf is missing and none is extra. -/
theorem valid_schema_length (valid : valid bytes table) :
    ∃ limits snapshot, Snapshot.check (Failure := Unit) (limits : Limits).snapshot bytes = .ok snapshot ∧
      snapshot.metadata.schema.length = table.schema.width + 1 := by
  obtain ⟨limits, ⟨derivation⟩⟩ := valid
  exact ⟨limits, derivation.snapshot, derivation.checked, schema_length derivation⟩

/-- The fixed `[INT32, BYTE_ARRAY]` profile is the width-two instance. -/
theorem fixed_le : WholeFile.valid ≤ valid :=
  Proofs.Formats.Parquet.WholeFile.Ordered.valid_le

end Silmaril.Formats.Parquet.WholeFile.Ordered
