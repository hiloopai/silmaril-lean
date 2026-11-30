module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.FilenamePrefix.Defs
public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.Prepared.Defs

/-! Reusable checked EOF for an immutable ordered filename-prefix listing. -/

@[expose] public section

namespace Silmaril.Formats.Hive.Manifest.FilenamePrefix.Prepared

open Silmaril.Relational Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open TypedPartitions (PartitionSchema)
open Int32ByteArrayGroup (Field)
open Int32ByteArrayGroup.File (Kind Value)
open PartitionPath.Positional (Encoding)

variable {Failure : Type} {int32 byteArray : Field} {partitions : PartitionSchema Kind}
variable {limits : Int32ByteArrayGroup.File.Limits} {lookup : String → Except Failure Bytes}
variable {maxCheckGroups : Nat}

/-- A checked paired manifest indexed by the original filename-prefix admission. -/
abbrev Checked (int32 byteArray : Field) (partitions : PartitionSchema Kind)
    (admission : Inventory.Limits) (maxFilenameBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (listing : List String)
    (limits : Int32ByteArrayGroup.File.Limits) (lookup : String → Except Failure Bytes) (maxCheckGroups : Nat) :=
  Int32ByteArray.Prepared.Checked int32 byteArray partitions limits lookup maxCheckGroups
    (FilenamePrefix.prepare int32 byteArray partitions admission maxFilenameBytes encoding options listing)

variable {admission : Inventory.Limits} {maxFilenameBytes : Nat} {encoding : Encoding}
variable {options : PartitionPath.Options} {listing : List String}

/-- The original literal data paths in caller order, including repeats. -/
def Checked.paths (checked : Checked int32 byteArray partitions admission maxFilenameBytes encoding
    options listing limits lookup maxCheckGroups) : List String :=
  Int32ByteArray.Prepared.Checked.paths checked

/-- Use the original filename-prefix admission and capture the paired readers
with bounded EOF checks. -/
def prepare (int32 byteArray : Field) (partitions : PartitionSchema Kind)
    (admission : Inventory.Limits) (maxFilenameBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (listing : List String)
    (limits : Int32ByteArrayGroup.File.Limits) (lookup : String → Except Failure Bytes) (maxCheckGroups : Nat) :
    Except (Inventory.Error Int32ByteArray.Ingress.CastError)
      (Checked int32 byteArray partitions admission maxFilenameBytes encoding options listing limits lookup
        maxCheckGroups) :=
  Int32ByteArray.Prepared.prepare int32 byteArray partitions limits lookup maxCheckGroups
    (FilenamePrefix.prepare int32 byteArray partitions admission maxFilenameBytes encoding options listing)

/-- Skip only explicitly rejected occurrences whose captured reader verified
EOF. Unknown predicates and unavailable certificates use the captured opener. -/
def Checked.run (checked : Checked int32 byteArray partitions admission maxFilenameBytes encoding
    options listing limits lookup maxCheckGroups)
    (projection : Scan.Projection (partitions.extend (Int32ByteArrayGroup.File.schema int32 byteArray)))
    (keep : Scan.Predicate partitions.toScan Value) :
    Events.Trace projection.schema Value (FileError (Int32ByteArray.Error Failure)) :=
  Int32ByteArray.Prepared.Checked.run checked projection keep

end Silmaril.Formats.Hive.Manifest.FilenamePrefix.Prepared
