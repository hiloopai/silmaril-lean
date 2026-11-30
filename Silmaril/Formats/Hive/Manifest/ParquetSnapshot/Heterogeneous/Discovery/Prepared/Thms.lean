module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Prepared.Defs
import Silmaril.Proofs.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Prepared

public section

namespace Silmaril.Formats.Hive.Manifest.Heterogeneous.Discovery.Prepared

open Silmaril.Relational Silmaril.Formats.Arrow
open Parquet.FlatProjection.Events (Cell)
open TypedPartitions (partitionCells)

variable {schema : Schema} {options : PartitionPath.Options} {admission : Inventory.Limits}
variable {limits : Parquet.FlatProjection.Events.Limits} {maxCheckGroups : Nat}
variable {bytes : String → Bytes} {listing : List String}

/-- A warm query preserves the projected schema, ordered rows and first
terminal outcome of the full selected reader on the captured listing. -/
theorem Checked.run_collect_eq_scan
    (checked : Checked schema options admission limits maxCheckGroups bytes listing)
    (predicate decision : Scan.Predicate schema.partitions.toScan Cell)
    (projection : Scan.Projection schema.output) :
    Except.ok (checked.run predicate decision projection).collect =
      (Discovery.scan schema options admission limits bytes listing).map
        (fun trace => (trace.scan projection (fun row => predicate (partitionCells row))).collect) :=
  Proofs.Formats.Hive.Manifest.Heterogeneous.Discovery.Prepared.run_collect_eq_scan
    checked predicate decision projection

/-- Preparation also preserves the original discovery admission error. -/
theorem prepare_run_collect_eq_scan (schema : Schema) (options : PartitionPath.Options)
    (admission : Inventory.Limits) (limits : Parquet.FlatProjection.Events.Limits) (maxCheckGroups : Nat)
    (bytes : String → Bytes) (listing : List String)
    (predicate decision : Scan.Predicate schema.partitions.toScan Cell)
    (projection : Scan.Projection schema.output) :
    (Prepared.prepare schema options admission limits maxCheckGroups bytes listing).map
      (fun checked => (checked.run predicate decision projection).collect) =
      (Discovery.scan schema options admission limits bytes listing).map
        (fun trace => (trace.scan projection (fun row => predicate (partitionCells row))).collect) :=
  Proofs.Formats.Hive.Manifest.Heterogeneous.Discovery.Prepared.prepare_run_collect_eq_scan
    schema options admission limits maxCheckGroups bytes listing predicate decision projection

end Silmaril.Formats.Hive.Manifest.Heterogeneous.Discovery.Prepared
