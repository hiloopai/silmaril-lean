module

public import Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Int32.Pruning.Defs
import Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.Logical.Int32.Pruning.Correctness

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Int32Pruning

open Silmaril.Relational
open Footer.Statistics.Int32 (Bounds)
open Snapshot.FlatInt32.Pruning (Comparison Query)

/-- A covering, excluding bound leaves no true predicate row in the group.
Nulls use the same unknown comparison as the shared row predicate. -/
theorem certifiedGroup_rejected {schema : ParquetSchema} (binding : Logical.Binding schema)
    (column : Fin schema.width) (query : Query) (position : query.column = column.val)
    (bound : Bounds) (batch : Scan.Columns schema FlatProjection.Events.Cell)
    (covers : Internal.Covers binding column bound batch) (excluded : query.excludes bound = true) :
    ∀ row ∈ (binding.batch batch).toRows,
      (Logical.int32Predicate query binding.schema row).getD false = false :=
  Proofs.Formats.Parquet.FlatProjection.Events.Logical.Int32Pruning.certifiedGroup_rejected
    binding column query position bound batch covers excluded

/-- Each omitted group has certified successful decoding at these exact
limits and a bound that excludes the shared predicate. Retained groups use
their original ordinals and decoder, even when a retained group fails. -/
theorem Checked.scan_equivalent {Cause : Type} {limits : FlatProjection.Events.Limits}
    {input : Bytes} {ordinals : Array Nat} {position : Nat} (checked : Checked limits input ordinals position)
    (comparison : Comparison) (value : Int32) (selection : (s : Schema) → Scan.Projection s) :
    Arrow.Events.EventStream.Equivalent (checked.scan (Cause := Cause) comparison value selection)
      (scanInt32 (readParquet limits input ordinals) ⟨position, comparison, value⟩ selection) :=
  Proofs.Formats.Parquet.FlatProjection.Events.Logical.Int32Pruning.scan_equivalent
    checked comparison value selection

end Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Int32Pruning
