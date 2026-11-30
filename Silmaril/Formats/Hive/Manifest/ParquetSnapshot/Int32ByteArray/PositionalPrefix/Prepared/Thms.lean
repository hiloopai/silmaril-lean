module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.PositionalPrefix.Prepared.Defs
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.PositionalPrefix.Thms
import Silmaril.Proofs.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.Prepared

public section

namespace Silmaril.Formats.Hive.Manifest.PositionalPrefix.Prepared

open Silmaril.Relational Silmaril.Formats.Parquet
open TypedPartitions (PartitionSchema)
open Int32ByteArrayGroup (Field)
open Int32ByteArrayGroup.File (Kind Value)
open PartitionPath.Positional (Encoding)

variable {Failure : Type} {int32 byteArray : Field} {partitions : PartitionSchema Kind}
variable {limits : Int32ByteArrayGroup.File.Limits} {lookup : String → Except Failure Bytes}
variable {maxCheckGroups : Nat}
variable {admission : Inventory.Limits} {maxDirectoryBytes : Nat} {encoding : Encoding}
variable {options : PartitionPath.Options} {listing : List String}

/-- Preparation keeps each original data path occurrence in caller order. -/
theorem Checked.paths_eq (checked : Checked int32 byteArray partitions admission maxDirectoryBytes encoding
    options listing limits lookup maxCheckGroups) :
    checked.paths = listing.filter Inventory.isDataPath :=
  Proofs.Formats.Hive.Manifest.Int32ByteArray.Prepared.paths_eq checked
    (PositionalPrefix.prepare_paths admission maxDirectoryBytes encoding options)

/-- A prepared scan has the same typed projected trace as a full scan, down
to batch boundaries and the first terminal outcome. -/
theorem Checked.run_eq_scan (checked : Checked int32 byteArray partitions admission maxDirectoryBytes encoding
    options listing limits lookup maxCheckGroups)
    (projection : Scan.Projection (partitions.extend (Int32ByteArrayGroup.File.schema int32 byteArray)))
    (keep : Scan.Predicate partitions.toScan Value) :
    Except.ok (checked.run projection keep) =
      PositionalPrefix.scan admission maxDirectoryBytes encoding options listing limits lookup projection keep :=
  Proofs.Formats.Hive.Manifest.Int32ByteArray.Prepared.run_eq_scan checked projection keep

/-- Preparation followed by scanning also preserves directory admission failures. -/
theorem prepare_run_eq_scan (admission : Inventory.Limits) (maxDirectoryBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (listing : List String)
    (limits : Int32ByteArrayGroup.File.Limits) (lookup : String → Except Failure Bytes) (maxCheckGroups : Nat)
    (projection : Scan.Projection (partitions.extend (Int32ByteArrayGroup.File.schema int32 byteArray)))
    (keep : Scan.Predicate partitions.toScan Value) :
    (prepare int32 byteArray partitions admission maxDirectoryBytes encoding options listing limits lookup
      maxCheckGroups).map (fun checked => checked.run projection keep) =
      PositionalPrefix.scan admission maxDirectoryBytes encoding options listing limits lookup projection keep :=
  Proofs.Formats.Hive.Manifest.Int32ByteArray.Prepared.prepare_run_eq_scan limits lookup maxCheckGroups
    (PositionalPrefix.prepare int32 byteArray partitions admission maxDirectoryBytes encoding options listing)
    projection keep

end Silmaril.Formats.Hive.Manifest.PositionalPrefix.Prepared
