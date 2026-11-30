module

public import Silmaril.Formats.Hive.Manifest.Inventory.Defs
public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.Ingress.Defs

/-! Reusable checked EOF for an immutable paired Parquet manifest. -/

public section

namespace Silmaril.Formats.Hive.Manifest.Int32ByteArray.Prepared

open Silmaril.Relational Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open TypedPartitions (PartitionSchema)
open Int32ByteArrayGroup (Field)
open Int32ByteArrayGroup.File (Kind Value)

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

/-- A profile supplies its original typed inventory result. -/
abbrev AdmissionResult (partitions : PartitionSchema Kind) :=
  Except (Inventory.Error Int32ByteArray.Ingress.CastError) (List (File partitions Value))

/-- Each admitted occurrence has its own literal lookup result, paired reader
and bounded EOF check, in the supplied inventory order. -/
structure Checked (int32 byteArray : Field) (partitions : PartitionSchema Kind)
    (limits : Int32ByteArrayGroup.File.Limits) (lookup : String → Except Failure Bytes)
    (maxCheckGroups : Nat) (inventory : AdmissionResult partitions) where
  private mk ::
  private entries : List (Entry limits int32 byteArray partitions lookup maxCheckGroups)
  private admitted : inventory = .ok (entries.map (·.file))

variable {inventory : AdmissionResult partitions}

/-- The literal data paths in caller order, including repeated occurrences. -/
def Checked.paths (checked : Checked int32 byteArray partitions limits lookup maxCheckGroups inventory) :
    List String :=
  checked.entries.map (·.file.path.declared)

/-- Capture the original opener for each admitted file. The extra group cap
limits certification. Uncertified readers and open failures remain available
to the ordinary scan. -/
def prepare (int32 byteArray : Field) (partitions : PartitionSchema Kind)
    (limits : Int32ByteArrayGroup.File.Limits) (lookup : String → Except Failure Bytes)
    (maxCheckGroups : Nat) (inventory : AdmissionResult partitions) :
    Except (Inventory.Error Int32ByteArray.Ingress.CastError)
      (Checked int32 byteArray partitions limits lookup maxCheckGroups inventory) :=
  match inventory with
  | .error reason => .error reason
  | .ok files => .ok ⟨files.map (capture limits int32 byteArray lookup maxCheckGroups), by
      simp [List.map_map, Function.comp_def, capture]⟩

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
def Checked.run (checked : Checked int32 byteArray partitions limits lookup maxCheckGroups inventory)
    (projection : Scan.Projection (partitions.extend (Int32ByteArrayGroup.File.schema int32 byteArray)))
    (keep : Scan.Predicate partitions.toScan Value) :
    Events.Trace projection.schema Value (FileError (Int32ByteArray.Error Failure)) :=
  ParquetScan.assembleTR (fun entry => entry.scan projection keep) checked.entries

end Silmaril.Formats.Hive.Manifest.Int32ByteArray.Prepared
