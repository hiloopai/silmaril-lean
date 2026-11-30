module

public import Silmaril.Formats.Hive.PartitionPath.Filename.Prefix.Defs
public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.PositionalPrefix.Defs

/-! Caller-ordered paired Parquet reads with optional trailing filename assignments. -/

@[expose] public section

namespace Silmaril.Formats.Hive.Manifest.FilenamePrefix

open Silmaril.Relational Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open TypedPartitions (PartitionSchema)
open Int32ByteArrayGroup (Field)
open Int32ByteArrayGroup.File (Kind Value)
open PartitionPath.Positional (Encoding)
open PositionalPrefix (partitionOptions)

variable {Failure : Type} {int32 byteArray : Field} {partitions : PartitionSchema Kind}

/-- Bind the filename assignments in declared schema order and preserve every
admitted literal occurrence in caller order. -/
def prepare (int32 byteArray : Field) (partitions : PartitionSchema Kind)
    (admission : Inventory.Limits) (maxFilenameBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (listing : List String) :
    Except (Inventory.Error Int32ByteArray.Ingress.CastError) (List (File partitions Value)) :=
  prepareInventoryWithFileParser (Int32ByteArrayGroup.File.schema int32 byteArray) partitions admission
    (PartitionPath.Filename.Prefix.parse maxFilenameBytes partitions.keys encoding)
    (partitionOptions partitions options) Int32ByteArray.Ingress.convert listing

/-- Read the selected pair at the original keys and keep each reached file's
outcome through partition filtering and projection. -/
def scan (admission : Inventory.Limits) (maxFilenameBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (listing : List String)
    (limits : Int32ByteArrayGroup.File.Limits) (lookup : String → Except Failure Bytes)
    (projection : Scan.Projection (partitions.extend (Int32ByteArrayGroup.File.schema int32 byteArray)))
    (keep : Scan.Predicate partitions.toScan Value) :
    Except (Inventory.Error Int32ByteArray.Ingress.CastError)
      (Events.Trace projection.schema Value (FileError (Int32ByteArray.Error Failure))) :=
  (prepare int32 byteArray partitions admission maxFilenameBytes encoding options listing).map
    (Manifest.scan (int32ByteArraySnapshotOpener limits int32 byteArray partitions lookup) projection keep)

end Silmaril.Formats.Hive.Manifest.FilenamePrefix
