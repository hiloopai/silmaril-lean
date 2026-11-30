module

import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.FilenamePrefix.Defs
meta import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.FilenamePrefix.Defs

open Silmaril.Formats Silmaril.Formats.Arrow Silmaril.Formats.Parquet Silmaril.Relational
open Hive.Manifest Hive.Manifest.FilenamePrefix
open Hive
open Hive.PartitionPath.Positional (Encoding)
open Int32ByteArrayGroup (Field)
open Int32ByteArrayGroup.File (Kind Value)

private def ordinal : Field := ⟨"ordinal", .required⟩
private def payload : Field := ⟨"payload", .optional⟩
private def physical := Int32ByteArrayGroup.File.schema ordinal payload

private def partitions : TypedPartitions.PartitionSchema Kind :=
  ⟨#[⟨"region", .byteArray .optional, .asNull⟩, ⟨"rank", .int32 .optional, .asNull⟩]⟩

private def admission : Inventory.Limits := ⟨16, 160⟩
private def options : PartitionPath.Options := {nullMarker := "!missing!"}

private def complete := "rank=19/z=_0007_A%2Eparquet"
private def omittedRank := "ignored_99/caf%C3%A9%5f%2f%252F_tail%GG.parquet"
private def root := "region=ignored/root.parquet"
private def marker := "%5F%5FHIVE%5FDEFAULT%5FPARTITION%5F%5F_marker.parquet"
private def endpoint := "west_-2147483648_D.parquet"
private def late := "fault/late.parquet"
private def listing := [complete, "folder/_metadata", omittedRank, root, marker, endpoint, omittedRank]
private def lateListing := [omittedRank, "_SUCCESS", complete, late, "unavailable.parquet"]

private def projection : Scan.Projection (partitions.extend physical) :=
  Scan.Projection.ofArray (#[2, 0, 3, 2, 1] : Array (Fin 4))

private abbrev ReadError := FileError (Int32ByteArray.Error String)
private abbrev AdmissionError := Inventory.Error Int32ByteArray.Ingress.CastError

private def lookup (fixture : Bytes) (path : String) : Except String Bytes :=
  if path = late then .ok ⟨fixture.data.set! 122 6⟩
  else if path ≠ "folder/_metadata" && listing.contains path then .ok fixture
  else .error path

private def require {α ε : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error reason => throw (IO.userError (reprStr reason))

private def check (condition : Bool) (label : String) : IO Unit :=
  unless condition do throw (IO.userError label)

private def expectAdmission (label : String) {α : Type} (actual : Except AdmissionError α)
    (expected : AdmissionError) : IO Unit :=
  match actual with
  | .error cause => check (cause == expected) s!"{label}: {repr cause}"
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly admitted")

private def prepareListing (paths : List String) (encoding : Encoding := .uri) :=
  FilenamePrefix.prepare ordinal payload partitions admission 128 encoding options paths

private def negatives : IO Unit := do
  expectAdmission "extra position" (prepareListing ["_SUCCESS", "west_7_extra_x.parquet"])
    (.entry 1 (.partitionPath "west_7_extra_x.parquet" (.segmentArity 2 3)))
  expectAdmission "empty token" (prepareListing ["west__x.parquet"])
    (.entry 0 (.partitionPath "west__x.parquet" .emptySegment))
  expectAdmission "empty suffix" (prepareListing ["west_7_"])
    (.entry 0 (.partitionPath "west_7_" .missingFilenameSuffix))
  expectAdmission "unsafe parent" (prepareListing ["../unused/west_x.parquet"])
    (.entry 0 (.relativePath "../unused/west_x.parquet" .invalidSegment))
  expectAdmission "invalid percent escape" (prepareListing ["%GG_x.parquet"])
    (.entry 0 (.partitionPath "%GG_x.parquet" .invalidEscape))
  discard <| require (prepareListing ["%GG_x.parquet"] .literal)
  expectAdmission "invalid decoded UTF-8" (prepareListing ["%FF_x.parquet"])
    (.entry 0 (.partitionPath "%FF_x.parquet" .invalidUtf8))
  expectAdmission "sign grammar" (prepareListing ["west_+7_x.parquet"])
    (.entry 0 (.binding "west_+7_x.parquet" (.conversion "rank" (.invalidInt32 "+7"))))
  expectAdmission "signed overflow" (prepareListing ["west_2147483648_x.parquet"])
    (.entry 0 (.binding "west_2147483648_x.parquet" (.conversion "rank" (.int32OutOfRange 2147483648))))
  expectAdmission "filename byte cap includes the suffix"
    (FilenamePrefix.prepare ordinal payload partitions admission 14 .uri options ["café_x.parquet"])
    (.entry 0 (.partitionPath "café_x.parquet" (.filenameByteLimit 14 15)))
  let rejectRank : TypedPartitions.PartitionSchema Kind :=
    ⟨partitions.fields.set! 1 ⟨"rank", .int32 .optional, .reject⟩⟩
  expectAdmission "nullable reject policy"
    (FilenamePrefix.prepare ordinal payload rejectRank admission 128 .uri options [omittedRank])
    (.entry 0 (.binding omittedRank (.missingKey "rank")))
  let requiredRank : TypedPartitions.PartitionSchema Kind :=
    ⟨partitions.fields.set! 1 ⟨"rank", .int32 .required, .asNull⟩⟩
  expectAdmission "required layout"
    (FilenamePrefix.prepare ordinal payload requiredRank admission 128 .uri options [omittedRank])
    (.entry 0 (.partitionPath omittedRank (.missingKey "rank")))
  expectAdmission "canonical marker collision"
    (FilenamePrefix.prepare ordinal payload partitions admission 128 .uri {} [marker])
    (.entry 0 (.partitionPath marker (.nullMarkerCollision "region")))

private def textCell (cell : Option Bytes) : String :=
  cell.elim "null" fun bytes =>
    "[" ++ String.intercalate ", " (bytes.data.toList.map (fun byte => toString byte.toNat)) ++ "]"

private def intCell (cell : Option Int32) : String :=
  cell.elim "null" (fun value => toString value.toInt)

private def report (label : String) (trace : Events.Trace projection.schema Value ReadError) : IO Unit := do
  let labels := List.ofFn fun i => (projection.schema.kind i).1
  IO.println (String.intercalate "\t" (label :: "schema" :: labels))
  IO.println (String.intercalate "\t" (label :: "batches" :: trace.batches.map (toString ∘ (·.rowCount))))
  for row in trace.rows do
    IO.println (String.intercalate "\t" [label, "row", textCell (row ⟨0, by decide⟩),
      intCell (row ⟨1, by decide⟩), intCell (row ⟨2, by decide⟩), textCell (row ⟨3, by decide⟩),
      textCell (row ⟨4, by decide⟩)])

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the pinned Parquet fixture path")
  let fixture : Bytes := ⟨← IO.FS.readBinFile path⟩
  check (fixture.data[122]! == 0) "unexpected late fixture byte"
  let run := fun encoding paths keep =>
    FilenamePrefix.scan admission 128 encoding options paths {} (lookup fixture) projection keep
  let files ← require (prepareListing listing)
  check (files.map (·.path.declared) == [complete, omittedRank, root, marker, endpoint, omittedRank])
    "the typed inventory must preserve caller order and repetitions"
  for (mode, encoding) in [("uri", Encoding.uri), ("literal", Encoding.literal)] do
    let trace ← require (run encoding listing (fun _ => some true))
    check (decide (trace.termination = .eos)) "a clean scan did not reach EOF"
    report mode trace
  let failed ← require (run .uri lateListing (fun _ => some true))
  let cause : Events.Termination ReadError :=
    .readError (.source late (.parquet (.groupFailure 2 (.byteArray (.page 2 1 "payload" 0 108 (.encoding 3))))))
  check (decide (failed.termination = cause)) "the first read failure lost its path, group or cause"
  report "late" failed
  let strict ← require (run .uri lateListing (fun row => (row ⟨1, by decide⟩).map (· == (7 : Int32))))
  check (decide (strict.termination = cause) && strict.rows.length == 5)
    "the scan must read through unknown partition tests and preserve their failures"
  negatives
