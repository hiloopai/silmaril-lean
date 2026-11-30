module

import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.PositionalPrefix.Defs
meta import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.PositionalPrefix.Defs
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.PositionalPrefix.Prepared.Defs
import all Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.Prepared.Defs
meta import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.PositionalPrefix.Prepared.Defs

open Silmaril.Formats Silmaril.Formats.Arrow Silmaril.Formats.Parquet Silmaril.Relational
open Hive.Manifest Hive.Manifest.PositionalPrefix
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

private def complete := "z=/0007/A.parquet"
private def omittedRank := "caf%C3%A9%2f%252F/B%2Eparquet"
private def root := "root.parquet"
private def marker := "__HIVE_DEFAULT_PARTITION__/marker.parquet"
private def endpoint := "west/-2147483648/D.parquet"
private def late := "fault/late.parquet"
private def alternate := "east/7/C.parquet"
private def excludedLate := "fault/-1/late.parquet"
private def unavailable := "missing/0/absent.parquet"
private def listing := [complete, "folder/_metadata", omittedRank, root, marker, endpoint, omittedRank]
private def lateListing := [omittedRank, "_SUCCESS", complete, late, "unavailable.parquet"]

private def projection : Scan.Projection (partitions.extend physical) :=
  Scan.Projection.ofArray (#[2, 0, 3, 2, 1] : Array (Fin 4))

private abbrev ReadError := FileError (Int32ByteArray.Error String)
private abbrev AdmissionError := Inventory.Error Int32ByteArray.Ingress.CastError

private def lookup (fixture : Bytes) (path : String) : Except String Bytes :=
  if path = late || path = excludedLate then .ok ⟨fixture.data.set! 122 6⟩
  else if path = alternate || (path ≠ "folder/_metadata" && listing.contains path) then .ok fixture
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
  PositionalPrefix.prepare ordinal payload partitions admission 128 encoding options paths

private def negatives : IO Unit := do
  expectAdmission "extra position" (prepareListing ["_SUCCESS", "west/7/extra/x.parquet"])
    (.entry 1 (.partitionPath "west/7/extra/x.parquet" (.segmentArity 2 3)))
  expectAdmission "empty interior" (prepareListing ["west//x.parquet"])
    (.entry 0 (.relativePath "west//x.parquet" .invalidSegment))
  expectAdmission "invalid percent escape" (prepareListing ["%GG/x.parquet"])
    (.entry 0 (.partitionPath "%GG/x.parquet" .invalidEscape))
  discard <| require (prepareListing ["%GG/x.parquet"] .literal)
  expectAdmission "invalid decoded UTF-8" (prepareListing ["%FF/x.parquet"])
    (.entry 0 (.partitionPath "%FF/x.parquet" .invalidUtf8))
  expectAdmission "sign grammar" (prepareListing ["west/+7/x.parquet"])
    (.entry 0 (.binding "west/+7/x.parquet" (.conversion "rank" (.invalidInt32 "+7"))))
  expectAdmission "signed overflow" (prepareListing ["west/2147483648/x.parquet"])
    (.entry 0 (.binding "west/2147483648/x.parquet" (.conversion "rank" (.int32OutOfRange 2147483648))))
  expectAdmission "directory byte cap"
    (PositionalPrefix.prepare ordinal payload partitions admission 3 .uri options ["café/x.parquet"])
    (.entry 0 (.partitionPath "café/x.parquet" (.directoryByteLimit 3 5)))
  let rejectRank : TypedPartitions.PartitionSchema Kind :=
    ⟨partitions.fields.set! 1 ⟨"rank", .int32 .optional, .reject⟩⟩
  expectAdmission "nullable reject policy"
    (PositionalPrefix.prepare ordinal payload rejectRank admission 128 .uri options [omittedRank])
    (.entry 0 (.binding omittedRank (.missingKey "rank")))
  let requiredRank : TypedPartitions.PartitionSchema Kind :=
    ⟨partitions.fields.set! 1 ⟨"rank", .int32 .required, .asNull⟩⟩
  expectAdmission "required layout"
    (PositionalPrefix.prepare ordinal payload requiredRank admission 128 .uri options [omittedRank])
    (.entry 0 (.partitionPath omittedRank (.missingKey "rank")))
  expectAdmission "canonical marker collision"
    (PositionalPrefix.prepare ordinal payload partitions admission 128 .uri {} [marker])
    (.entry 0 (.partitionPath marker (.nullMarkerCollision "region")))

private def textCell (cell : Option Bytes) : String :=
  cell.elim "null" fun bytes => reprStr (bytes.data.toList.map UInt8.toNat)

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

private def lateCause (path : String) : Events.Termination ReadError :=
  .readError (.source path (.parquet (.groupFailure 2 (.byteArray (.page 2 1 "payload" 0 108 (.encoding 3))))))

private def checkPrepared (fixture : Bytes) : IO Unit := do
  let paths := [complete, omittedRank, endpoint, alternate, root, complete]
  let keep : Scan.Predicate partitions.toScan Value :=
    fun row => (row ⟨1, by decide⟩).map (· == (7 : Int32))
  let capture := fun paths cap =>
    PositionalPrefix.Prepared.prepare ordinal payload partitions admission 128 .uri options paths {}
      (lookup fixture) cap
  let prepared ← require (capture ("_SUCCESS" :: paths) 3)
  check (prepared.paths == paths) "prepared paths lost literal spelling, order or multiplicity"
  check (prepared.entries.map (·.canSkip keep) == [false, false, true, false, false, false])
    "only the verified, explicitly rejected occurrence can be skipped"
  let clean := prepared.run projection keep
  check (decide (clean.termination = .eos)) "prepared scan lost EOF"
  report "prepared" clean
  IO.println "prepared\tterminal\teos"
  check ((prepared.run projection (fun _ => some true)).rows.length == 30)
    "the same captured reader must support a different predicate"
  let capped ← require (capture paths 2)
  check (capped.entries.all (fun entry => !entry.eof)) "over-cap readers must remain uncertified"
  let fallback := capped.run projection keep
  check (decide (fallback.termination = .eos)) "group cap changed ordinary execution"
  report "prepared-cap" fallback
  IO.println "prepared-cap\tterminal\teos"
  let failed ← require (capture (paths ++ [excludedLate, unavailable, alternate]) 3)
  check (failed.entries.map (·.canSkip keep) == [false, false, true, false, false, false, false, false, false])
    "an explicitly rejected late error or lookup failure cannot be skipped"
  let broken := failed.run projection keep
  check (decide (broken.termination = lateCause excludedLate))
    "the excluded file's first terminal error must keep the original path, group and cause"
  report "prepared-late" broken
  IO.println s!"prepared-late\tterminal\tread-error\t{excludedLate}\t2"
  let unknown ← require (capture [omittedRank, late, unavailable] 3)
  check (decide ((unknown.run projection keep).termination = lateCause late))
    "an unknown predicate must preserve its late decoder error"
  let missing ← require (capture [endpoint, unavailable, alternate] 3)
  check (decide ((missing.run projection keep).termination = .readError (.open unavailable (.lookup unavailable))))
    "an explicitly rejected failed lookup must still terminate the scan"
  expectAdmission "prepared admission" (capture ["_SUCCESS", "west/+7/x.parquet"] 3)
    (.entry 1 (.binding "west/+7/x.parquet" (.conversion "rank" (.invalidInt32 "+7"))))

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the pinned Parquet fixture path")
  let fixture : Bytes := ⟨← IO.FS.readBinFile path⟩
  check (fixture.data[122]! == 0) "unexpected late fixture byte"
  let run := fun encoding paths keep =>
    PositionalPrefix.scan admission 128 encoding options paths {} (lookup fixture) projection keep
  let files ← require (prepareListing listing)
  check (files.map (·.path.declared) == [complete, omittedRank, root, marker, endpoint, omittedRank])
    "the typed inventory must preserve caller order and repetitions"
  for (mode, encoding) in [("uri", Encoding.uri), ("literal", Encoding.literal)] do
    let trace ← require (run encoding listing (fun _ => some true))
    check (decide (trace.termination = .eos)) "a clean scan did not reach EOF"
    report mode trace
  let failed ← require (run .uri lateListing (fun _ => some true))
  let cause := lateCause late
  check (decide (failed.termination = cause)) "the first read failure lost its path, group or cause"
  report "late" failed
  let strict ← require (run .uri lateListing (fun row => (row ⟨1, by decide⟩).map (· == (7 : Int32))))
  check (decide (strict.termination = cause) && strict.rows.length == 5)
    "the scan must read through unknown partition tests and preserve their failures"
  checkPrepared fixture
  negatives
