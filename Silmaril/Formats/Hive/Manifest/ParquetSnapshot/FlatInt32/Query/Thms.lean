module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Query.Defs
import Silmaril.Formats.Hive.Manifest.Pruning.Thms
import Silmaril.Proofs.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Query

public section

namespace Silmaril.Formats.Hive.Manifest.FlatInt32Query

open Silmaril.Relational Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open TypedPartitions (PartitionSchema Convert)
open Snapshot.FlatInt32 (Cell Limits)

variable {physical : Scan.Schema String Unit} {partitions : PartitionSchema Unit}
variable {Failure AdmissionFailure : Type}

/-- File selection runs before lookup. Only the stable restriction of the
supplied occurrences is passed to the checked reader. -/
theorem run_eq_retained (query : Query partitions) (limits : Limits) (lookup : String → Except Failure Bytes)
    (decision : Scan.Predicate partitions.toScan Cell)
    (projection : Scan.Projection (partitions.extend physical)) (files : List (File partitions Cell)) :
    run query limits lookup decision projection files =
      (scan (prunedOpener query limits lookup) (Scan.Projection.id _) (keepFile decision)
        (files.filter fun file => (decision file.cells).getD true)).scan projection query.predicate := by
  unfold run
  erw [scanSkippingRejected_eq_scan_filter]
  rfl

/-- Skipping files and groups preserves the exact full observation of the
unpruned query under their separate source contracts. Errors in retained
files keep the literal path, stage, original group ordinal and cause. -/
theorem run_equivalent (query : Query partitions) (limits : Limits) (lookup : String → Except Failure Bytes)
    (decision : Scan.Predicate partitions.toScan Cell)
    (projection : Scan.Projection (partitions.extend physical)) (files : List (File partitions Cell))
    (partitionSound : PartitionSound query limits lookup decision files physical)
    (boundsSound : BoundsSound query limits lookup decision files physical) :
    Events.EventStream.Equivalent (.ok ⟨projection.schema, run query limits lookup decision projection files⟩)
      (.ok ⟨projection.schema, reference query limits lookup projection files⟩) :=
  Proofs.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.run_equivalent
    query limits lookup decision projection files partitionSound boundsSound

/-- The ordered entry point preserves indexed listing admission errors. With
sound skips, it emits the reference observation over the ordered file list. -/
theorem runOrdered_collect_eq_reference (query : Query partitions) (limits : Limits)
    (lookup : String → Except Failure Bytes) (decision : Scan.Predicate partitions.toScan Cell)
    (projection : Scan.Projection (partitions.extend physical)) (admission : Inventory.Limits)
    (options : PartitionPath.Options) (convert : Convert Cell AdmissionFailure) (listing : List String)
    (sound : ∀ files, prepareOrderedInventory physical partitions admission options convert listing = .ok files →
      PartitionSound query limits lookup decision files physical ∧
      BoundsSound query limits lookup decision files physical) :
    (runOrdered query limits lookup decision projection admission options convert listing).map
      Events.Trace.collect =
    (prepareInventoryReference physical partitions admission options convert listing).map
      (fun files => (reference query limits lookup projection (Inventory.orderFiles files)).collect) :=
  Proofs.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.runOrdered_collect_eq_reference
    query limits lookup decision projection admission options convert listing sound

end Silmaril.Formats.Hive.Manifest.FlatInt32Query
