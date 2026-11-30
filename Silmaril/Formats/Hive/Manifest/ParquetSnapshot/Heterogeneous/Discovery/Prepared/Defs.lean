module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Defs

/-! Checked file omission for one immutable heterogeneous discovery result. -/

public section

namespace Silmaril.Formats.Hive.Manifest.Heterogeneous.Discovery.Prepared

open Silmaril.Relational Silmaril.Formats.Arrow
open Parquet.FlatProjection.Events (Cell)
open TypedPartitions (partitionCells)

variable {schema : Schema} {options : PartitionPath.Options} {admission : Inventory.Limits}
variable {limits : Parquet.FlatProjection.Events.Limits} {maxCheckGroups : Nat}
variable {bytes : String → Bytes} {listing : List String}

/-- Check decoder success one original group at a time and discard its batch. -/
private def groupsFinish (physical : Parquet.FlatProjection.Events.Checked)
    (limits : Parquet.FlatProjection.Events.Limits) (groups : List Nat) : Bool :=
  groups.all fun group =>
    match physical.readGroup limits group with
    | .ok _ => true
    | .error _ => false

private def certify (limits : Parquet.FlatProjection.Events.Limits) (maxCheckGroups : Nat) :
    Except FileError (BoundFile schema) → Bool
  | .error _ => false
  | .ok bound =>
    decide (bound.physical.snapshot.groupCount ≤ maxCheckGroups) &&
      groupsFinish bound.physical limits bound.physical.indices

private structure Captured (schema : Schema) (options : PartitionPath.Options)
    (limits : Parquet.FlatProjection.Events.Limits) (maxCheckGroups : Nat) (bytes : String → Bytes) where
  occurrence : Occurrence
  tagged : Heterogeneous.Entry × Nat
  captured : Discovery.entry bytes occurrence = tagged
  result : Except FileError (BoundFile schema)
  opened : bindFile schema options limits tagged.1 = result
  eof : Bool
  verified : certify limits maxCheckGroups result = eof

private def capture (schema : Schema) (options : PartitionPath.Options)
    (limits : Parquet.FlatProjection.Events.Limits) (maxCheckGroups : Nat)
    (bytes : String → Bytes) (occurrence : Occurrence) :
    Captured schema options limits maxCheckGroups bytes :=
  let tagged := Discovery.entry bytes occurrence
  let result := bindFile schema options limits tagged.1
  ⟨occurrence, tagged, rfl, result, rfl, certify limits maxCheckGroups result, rfl⟩

/-- Capture the ordered listing, exact reader binding and checked exhaustion
result for each occurrence. Only preparation invokes the byte supplier. -/
structure Checked (schema : Schema) (options : PartitionPath.Options) (admission : Inventory.Limits)
    (limits : Parquet.FlatProjection.Events.Limits) (maxCheckGroups : Nat)
    (bytes : String → Bytes) (listing : List String) where
  private mk ::
  private files : List (Captured schema options limits maxCheckGroups bytes)
  private admitted : discover schema options admission listing = .ok (files.map (·.occurrence))

/-- Use existing discovery and reader bounds. An additional group cap limits
EOF certification only. Keep failed opens and failed or unavailable EOF
checks in place for ordinary query execution. -/
def prepare (schema : Schema) (options : PartitionPath.Options) (admission : Inventory.Limits)
    (limits : Parquet.FlatProjection.Events.Limits) (maxCheckGroups : Nat)
    (bytes : String → Bytes) (listing : List String) :
    Except Discovery.Error (Checked schema options admission limits maxCheckGroups bytes listing) :=
  match admitted : discover schema options admission listing with
  | .error cause => .error cause
  | .ok occurrences => .ok ⟨occurrences.map (capture schema options limits maxCheckGroups bytes), by
      simpa [List.map_map, Function.comp_def, capture] using admitted⟩

private def Captured.trace (file : Captured schema options limits maxCheckGroups bytes)
    (predicate decision : Scan.Predicate schema.partitions.toScan Cell) : Trace schema :=
  match file.result with
  | .error cause => ⟨[], .readError (.file file.tagged.2 file.tagged.1.path cause)⟩
  | .ok bound =>
    if file.eof && (decision bound.partition.cells == some false &&
        predicate bound.partition.cells == some false) then
      ⟨[], .eos⟩
    else extend file.tagged bound.partition.cells (bound.trace limits)

/-- Omit a file only with checked EOF and explicit false results from both
partition tests. Unknown decisions keep the captured reader path. -/
def Checked.run (checked : Checked schema options admission limits maxCheckGroups bytes listing)
    (predicate decision : Scan.Predicate schema.partitions.toScan Cell)
    (projection : Scan.Projection schema.output) :
    Events.Trace projection.schema Cell Heterogeneous.Error :=
  (ParquetScan.assembleTR (fun file => file.trace predicate decision) checked.files).scan
    projection (fun row => predicate (partitionCells row))

end Silmaril.Formats.Hive.Manifest.Heterogeneous.Discovery.Prepared
