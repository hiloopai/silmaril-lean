module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.PositionalPrefix.Defs

/-! Reusable checked EOF for an immutable ordered directory-prefix listing. -/

public section

namespace Silmaril.Formats.Hive.Manifest.PositionalPrefix.Prepared

open Silmaril.Relational Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open TypedPartitions (PartitionSchema)
open Int32ByteArrayGroup (Field)
open Int32ByteArrayGroup.File (Kind Value)
open PartitionPath.Positional (Encoding)

variable {Failure : Type} {int32 byteArray : Field} {partitions : PartitionSchema Kind}
variable {limits : Int32ByteArrayGroup.File.Limits} {lookup : String → Except Failure Bytes}
variable {maxCheckGroups : Nat}

private abbrev OpenResult (Failure : Type) (int32 byteArray : Field) :=
  Except (Int32ByteArray.Error Failure)
    (Opened Nat (Int32ByteArrayGroup.File.schema int32 byteArray) Value (Int32ByteArray.Error Failure))

private def certify (maxCheckGroups : Nat) : OpenResult Failure int32 byteArray → Bool
  | .error _ => false
  | .ok opened =>
    decide (opened.source.groups.length ≤ maxCheckGroups) &&
      Reader.groupsFinish opened.source.readGroup opened.source.groups

private structure Entry (limits : Int32ByteArrayGroup.File.Limits) (int32 byteArray : Field)
    (partitions : PartitionSchema Kind) (lookup : String → Except Failure Bytes) (maxCheckGroups : Nat) where
  file : File partitions Value
  input : Except Failure Bytes
  captured : lookup file.path.declared = input
  result : OpenResult Failure int32 byteArray
  opened : int32ByteArraySnapshotOpener limits int32 byteArray partitions (fun _ => input)
    file.path.declared = result
  eof : Bool
  verified : certify maxCheckGroups result = eof

private def capture (limits : Int32ByteArrayGroup.File.Limits) (int32 byteArray : Field)
    (lookup : String → Except Failure Bytes) (maxCheckGroups : Nat) (file : File partitions Value) :
    Entry limits int32 byteArray partitions lookup maxCheckGroups :=
  let input := lookup file.path.declared
  let result := int32ByteArraySnapshotOpener limits int32 byteArray partitions (fun _ => input) file.path.declared
  ⟨file, input, rfl, result, rfl, certify maxCheckGroups result, rfl⟩

/-- Each admitted occurrence has its own literal lookup result, paired reader
and bounded EOF check. The original directory-prefix admission fixes their order. -/
structure Checked (int32 byteArray : Field) (partitions : PartitionSchema Kind)
    (admission : Inventory.Limits) (maxDirectoryBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (listing : List String)
    (limits : Int32ByteArrayGroup.File.Limits) (lookup : String → Except Failure Bytes) (maxCheckGroups : Nat) where
  private mk ::
  private entries : List (Entry limits int32 byteArray partitions lookup maxCheckGroups)
  private admitted : PositionalPrefix.prepare int32 byteArray partitions admission maxDirectoryBytes encoding
    options listing = .ok (entries.map (·.file))

variable {admission : Inventory.Limits} {maxDirectoryBytes : Nat} {encoding : Encoding}
variable {options : PartitionPath.Options} {listing : List String}

/-- The literal data paths in caller order, including repeated occurrences. -/
def Checked.paths (checked : Checked int32 byteArray partitions admission maxDirectoryBytes encoding
    options listing limits lookup maxCheckGroups) : List String :=
  checked.entries.map (·.file.path.declared)

/-- Reuse directory-prefix admission and the full paired opener. The extra
group cap limits certification. Over-cap sources and failures stay available
to the ordinary scan. -/
def prepare (int32 byteArray : Field) (partitions : PartitionSchema Kind)
    (admission : Inventory.Limits) (maxDirectoryBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (listing : List String)
    (limits : Int32ByteArrayGroup.File.Limits) (lookup : String → Except Failure Bytes) (maxCheckGroups : Nat) :
    Except (Inventory.Error Int32ByteArray.Ingress.CastError)
      (Checked int32 byteArray partitions admission maxDirectoryBytes encoding options listing limits lookup
        maxCheckGroups) :=
  match admitted : PositionalPrefix.prepare int32 byteArray partitions admission maxDirectoryBytes encoding
      options listing with
  | .error reason => .error reason
  | .ok files => .ok ⟨files.map (capture limits int32 byteArray lookup maxCheckGroups), by
      simpa [List.map_map, Function.comp_def, capture] using admitted⟩

private def Entry.canSkip (entry : Entry limits int32 byteArray partitions lookup maxCheckGroups)
    (keep : Scan.Predicate partitions.toScan Value) : Bool :=
  keep entry.file.cells == some false && entry.eof

private def Entry.scan (entry : Entry limits int32 byteArray partitions lookup maxCheckGroups)
    (projection : Scan.Projection (partitions.extend (Int32ByteArrayGroup.File.schema int32 byteArray)))
    (keep : Scan.Predicate partitions.toScan Value) :
    Events.Trace projection.schema Value (FileError (Int32ByteArray.Error Failure)) :=
  if entry.canSkip keep then ⟨[], .eos⟩
  else scanFile (fun _ => entry.result) projection keep entry.file

/-- Skip only explicitly rejected occurrences whose captured reader verified
EOF. Unknown predicates and unavailable certificates use the captured opener. -/
def Checked.run (checked : Checked int32 byteArray partitions admission maxDirectoryBytes encoding
    options listing limits lookup maxCheckGroups)
    (projection : Scan.Projection (partitions.extend (Int32ByteArrayGroup.File.schema int32 byteArray)))
    (keep : Scan.Predicate partitions.toScan Value) :
    Events.Trace projection.schema Value (FileError (Int32ByteArray.Error Failure)) :=
  ParquetScan.assembleTR (fun entry => entry.scan projection keep) checked.entries

end Silmaril.Formats.Hive.Manifest.PositionalPrefix.Prepared
