module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Query.Prepared.Defs
import Silmaril.Proofs.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Query.Prepared

public section

namespace Silmaril.Formats.Hive.Manifest.FlatInt32Query.Prepared

open Silmaril.Relational Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open TypedPartitions (PartitionSchema Convert)
open Snapshot.FlatInt32
open Snapshot.FlatInt32.Pruning (Comparison)

variable {physical : Scan.Schema String Unit} {partitions : PartitionSchema Unit}
variable {limits : Pruning.Validation.Limits} {column : Fin physical.width}
variable {lookup : String → Except Unit Bytes}

/-- Preserve listing errors and the original sorted sequence of occurrences. -/
theorem prepare_files_eq_reference {AdmissionFailure : Type} (limits : Pruning.Validation.Limits)
    (physical : Scan.Schema String Unit) (partitions : PartitionSchema Unit)
    (column : Fin physical.width) (lookup : String → Except Unit Bytes) (admission : Inventory.Limits)
    (options : PartitionPath.Options) (convert : Convert Cell AdmissionFailure) (listing : List String) :
    (prepare limits physical partitions column lookup admission options convert listing).map Checked.files =
      (prepareInventoryReference physical partitions admission options convert listing).map Inventory.orderFiles :=
  Proofs.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Prepared.prepare_files_eq_reference
    limits physical partitions column lookup admission options convert listing

/-- Preserve the projected schema, ordered rows and first terminal outcome.
Only the file skip premise remains. The prepared sources establish group
soundness or supply the full reader. -/
theorem Checked.run_equivalent (prepared : Checked limits physical partitions column lookup)
    (partition decision : Scan.Predicate partitions.toScan Cell)
    (comparison : Comparison) (value : Int32)
    (projection : Scan.Projection (partitions.extend physical)) :
    let query : Query partitions := ⟨partition, ⟨column.val, comparison, value⟩⟩
    PartitionSound query limits.reader lookup decision prepared.files physical →
    Events.EventStream.Equivalent
      (.ok ⟨projection.schema, prepared.run partition decision comparison value projection⟩)
      (.ok ⟨projection.schema, reference query limits.reader lookup projection prepared.files⟩) :=
  Proofs.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Prepared.run_equivalent
    prepared partition decision comparison value projection

end Silmaril.Formats.Hive.Manifest.FlatInt32Query.Prepared
