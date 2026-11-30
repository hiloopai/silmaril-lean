module

public import Silmaril.Formats.Hive.Manifest.Inventory.Defs
public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.Ingress.Defs
public import Silmaril.Formats.Hive.PartitionPath.Positional.Prefix.Defs

/-! Ordered paired Parquet reads with optional trailing directory assignments. -/

@[expose] public section

namespace Silmaril.Formats.Hive.Manifest.PositionalPrefix

open Silmaril.Relational Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open TypedPartitions (PartitionSchema)
open Int32ByteArrayGroup (Field)
open Int32ByteArrayGroup.File (Kind Value)
open PartitionPath.Positional (Encoding)

variable {Failure : Type} {int32 byteArray : Field} {partitions : PartitionSchema Kind}

/-- Required layouts always need a present directory value. Nullable fields
use their declared missing policy. -/
def partitionOptions (partitions : PartitionSchema Kind) (options : PartitionPath.Options) :
    PartitionPath.Options :=
  let required := partitions.fields.toList.filterMap fun field =>
    if Int32ByteArray.Ingress.layout field.kind = .required then some field.name else none
  { options with requiredKeys := options.requiredKeys ++ required }

/-- Bind positional assignments using the declared partition schema order.
Keep the admitted data occurrences in supplied listing order. -/
def prepare (int32 byteArray : Field) (partitions : PartitionSchema Kind)
    (admission : Inventory.Limits) (maxDirectoryBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (listing : List String) :
    Except (Inventory.Error Int32ByteArray.Ingress.CastError) (List (File partitions Value)) :=
  prepareInventoryWith (Int32ByteArrayGroup.File.schema int32 byteArray) partitions admission
    (PartitionPath.Positional.Prefix.parse maxDirectoryBytes partitions.keys encoding)
    (partitionOptions partitions options) Int32ByteArray.Ingress.convert listing

/-- Read the selected physical pair and project the declared virtual fields.
Partition filtering leaves each reached file's terminal outcome observable. -/
def scan (admission : Inventory.Limits) (maxDirectoryBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (listing : List String)
    (limits : Int32ByteArrayGroup.File.Limits) (lookup : String → Except Failure Bytes)
    (projection : Scan.Projection (partitions.extend (Int32ByteArrayGroup.File.schema int32 byteArray)))
    (keep : Scan.Predicate partitions.toScan Value) :
    Except (Inventory.Error Int32ByteArray.Ingress.CastError)
      (Events.Trace projection.schema Value (FileError (Int32ByteArray.Error Failure))) :=
  (prepare int32 byteArray partitions admission maxDirectoryBytes encoding options listing).map
    (Manifest.scan (int32ByteArraySnapshotOpener limits int32 byteArray partitions lookup) projection keep)

end Silmaril.Formats.Hive.Manifest.PositionalPrefix
