module

import Batteries.Data.Except
import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Query.Prepared.Defs

namespace Silmaril.Formats.Hive.Manifest.FlatInt32Query.Prepared

open Silmaril.Relational Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open TypedPartitions (PartitionSchema Convert)
open Snapshot.FlatInt32 (Cell)
open Snapshot.FlatInt32.Pruning

private def nullable : Bytes :=
  ⟨include_bytes "../../../../../../../../data/parquet-int32-row-group-pruning/nullable.parquet"⟩

private def empty : Bytes :=
  ⟨include_bytes "../../../../../../../../data/hive-flat-int32-query/empty.parquet"⟩

private def replace (offset : Nat) (value : UInt8) : Bytes :=
  ⟨(nullable.data.extract 0 offset).push value ++ nullable.data.extract (offset + 1) nullable.length⟩

private def physical : Scan.Schema String Unit :=
  ⟨2, fun i => (if i.val = 0 then "payload" else "number", ())⟩
private def number : Fin physical.width := ⟨1, by decide⟩
private def partitions : PartitionSchema Unit := ⟨#[⟨"year", (), .asNull⟩]⟩
private def convert : Convert Cell Unit := fun _ text =>
  match text.toInt? with
  | some value => if -(2 ^ 31) ≤ value ∧ value < 2 ^ 31 then .ok (Int32.ofInt value) else .error ()
  | none => .error ()

private def year : Scan.Predicate partitions.toScan Cell :=
  fun row => (row (0 : Fin 1)).map (fun value => decide (7 ≤ value.toInt))

private def projection : Scan.Projection (partitions.extend physical) :=
  Scan.Projection.ofArray (#[2, 0, 2] : Array (Fin 3))

private def paths := ["year=9/z.parquet", "year=7/empty.parquet", "year=%37/a.parquet", "_SUCCESS",
  "year=2/rejected.parquet", "year=%37/a.parquet"]

private def lookup : String → Except Unit Bytes
  | "year=%37/a.parquet" | "year=2/rejected.parquet" | "year=9/z.parquet" => .ok nullable
  | "year=7/empty.parquet" => .ok empty
  | "year=7/late.parquet" => .ok (replace 352 0)
  | "year=7/unusable.parquet" => .ok (replace 260 0)
  | "year=7/misleading.parquet" => .ok (replace 666 8)
  | _ => .error ()

private def admitted (source : String → Except Unit Bytes) (listing : List String)
    (limits : Validation.Limits := {}) :=
  prepare limits physical partitions number source ⟨16, 128⟩ {} convert listing

private def require {α ε : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error reason => throw (IO.userError (reprStr reason))

private def check (condition : Bool) (label : String) : IO Unit :=
  unless condition do throw (IO.userError label)

private structure Observed where
  schema : List String
  rows : List (List (Option Int32))
  outcome : Events.Termination (ReadError Unit)
  deriving DecidableEq

private def observe {s : Scan.Schema String Unit} (trace : Events.Trace s Cell (ReadError Unit)) :
    Observed :=
  ⟨List.ofFn (fun i => (s.kind i).1), trace.rows.map List.ofFn, trace.termination⟩

private def rows (part : Int32) (values : List Int32) : List (List (Option Int32)) :=
  values.map fun value => [some part, some value, some part]

private def filtered (part : Int32) := rows part [11, 13, 31, 31]

private def sourceError (path : String) (group : Nat) : Events.Termination (ReadError Unit) :=
  .readError (.source path (.decode group (.profile (.page (.header (.missingField 1))))))

private def checkTrace (label : String) (trace : Events.Trace projection.schema Cell (ReadError Unit))
    (sizes : List Nat) (selected : List (List (Option Int32)))
    (outcome : Events.Termination (ReadError Unit)) : IO Unit := do
  let observed := observe trace
  check (decide (observed = ⟨["year", "payload", "year"], selected, outcome⟩)) s!"{label}: observation"
  check (trace.batches.map (·.rowCount) == sizes) s!"{label}: batches"
  for row in observed.rows do
    IO.println ("hive-prepared\t" ++ label ++ "\t" ++ "\t".intercalate
      (row.map fun value => (value.map toString).getD "null"))

public def runRegression : IO Unit := do
  let prepared ← require (admitted lookup paths)
  check (prepared.files.map (·.path.declared) ==
    ["year=%37/a.parquet", "year=%37/a.parquet", "year=2/rejected.parquet",
      "year=7/empty.parquet", "year=9/z.parquet"]) "ordered literal occurrences"
  let cleanRows := filtered 7 ++ filtered 7 ++ filtered 9
  checkTrace "clean" (prepared.run year year .lt 0 projection) [2, 0, 2, 2, 0, 2, 2, 0, 2] cleanRows .eos
  checkTrace "unknown-clean" (prepared.run year (fun _ => none) .lt 0 projection)
    [2, 0, 2, 2, 0, 2, 0, 0, 0, 2, 0, 2] cleanRows .eos
  check (decide (observe (prepared.run year (fun _ => some false) .lt 0 projection) =
    ⟨["year", "payload", "year"], cleanRows, .eos⟩)) "false decision needs logical rejection"
  checkTrace "greater" (prepared.run year year .gt 0 projection) [3, 0, 3, 0, 3, 0]
    (rows 7 [100, 101, 102] ++ rows 7 [100, 101, 102] ++ rows 9 [100, 101, 102]) .eos
  check (decide (observe (prepared.run year year .lt 0 (Scan.Projection.ofArray #[])) =
    ⟨[], List.replicate 12 [], .eos⟩)) "zero-column projection"

  let late ← require (admitted lookup ("year=7/late.parquet" :: paths))
  let prefixRows := filtered 7 ++ filtered 7 ++ rows 7 [11, 13]
  checkTrace "late" (late.run year year .lt 0 projection) [2, 0, 2, 2, 0, 2, 0, 2, 0] prefixRows
    (sourceError "year=7/late.parquet" 3)
  let unusable ← require (admitted lookup ("year=7/unusable.parquet" :: paths))
  checkTrace "unusable" (unusable.run year year .lt 0 projection) [2, 0, 2, 2, 0, 2, 2] prefixRows
    (sourceError "year=7/unusable.parquet" 2)
  let rejectedPath := "year=2/rejected.parquet"
  let rejectedLate path := if path = rejectedPath then .ok (replace 260 0) else lookup path
  let rejected ← require (admitted rejectedLate ("year=7/late.parquet" :: paths))
  checkTrace "rejected-late" (rejected.run year year .lt 0 projection) [2, 0, 2, 2, 0, 2, 0]
    (filtered 7 ++ filtered 7) (sourceError rejectedPath 2)
  let capped ← require (admitted lookup [rejectedPath] {maxGroups := 3})
  let cappedTrace := capped.run year year .lt 0 projection
  check (cappedTrace.batches.map (·.rowCount) == [0, 0, 0, 0] &&
    decide (cappedTrace.termination = .eos)) "the group cap prevents file skipping"

  let misleading ← require (admitted lookup ["year=7/misleading.parquet"])
  checkTrace "misleading" (misleading.run year year .lt 8 projection) [1, 2, 0, 3]
    (rows 7 [100, 11, 13, 31, 31, 33]) .eos

  let unavailable path := if path = "year=2/rejected.parquet" then .error () else lookup path
  let unknown ← require (admitted unavailable ("year=7/late.parquet" :: paths))
  checkTrace "unknown" (unknown.run year (fun _ => none) .lt 0 projection) [2, 0, 2, 2, 0, 2]
    (filtered 7 ++ filtered 7) (.readError (.open "year=2/rejected.parquet" (.input (.lookup ()))))
  check (decide (observe (unknown.run year year .lt 0 projection) =
    observe (unknown.run year (fun _ => none) .lt 0 projection))) "explicit false keeps the lookup failure"
  let nullPartition ← require (admitted lookup ["unknown.parquet"])
  check (decide ((nullPartition.run year year .lt 0 projection).termination =
    .readError (.open "unknown.parquet" (.input (.lookup ()))))) "null partition keeps the lookup failure"
  let nullAvailable ← require (admitted (fun _ => .ok nullable) ["unknown.parquet"])
  let nullTrace := nullAvailable.run year (fun _ => some false) .lt 0 projection
  check (nullTrace.batches.map (·.rowCount) == [0, 0, 0] &&
    decide (nullTrace.termination = .eos)) "unknown logical predicate prevents file skipping"

  check (match admitted lookup ["_SUCCESS", "../bad.parquet", "year=%37/a.parquet"] with
    | .error (.entry 1 (.relativePath "../bad.parquet" .invalidSegment)) => true
    | _ => false) "indexed listing admission error"

end Silmaril.Formats.Hive.Manifest.FlatInt32Query.Prepared
