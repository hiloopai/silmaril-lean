module

import Batteries.Data.Except
import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Query.Thms
meta import Batteries.Data.Except
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Query.Defs

namespace Silmaril.Formats.Hive.Manifest.FlatInt32Query

open Silmaril.Relational Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open TypedPartitions (PartitionSchema Convert)
open Snapshot.FlatInt32 (Cell)

private def nullable : Bytes :=
  ⟨include_bytes "../../../../../../../data/parquet-int32-row-group-pruning/nullable.parquet"⟩

private def empty : Bytes :=
  ⟨include_bytes "../../../../../../../data/hive-flat-int32-query/empty.parquet"⟩

private def replaceByte (bytes : Bytes) (index : Nat) (value : UInt8) : Bytes :=
  ⟨(bytes.data.extract 0 index).push value ++ bytes.data.extract (index + 1) bytes.length⟩

-- Pinned fixture offsets also checked by the producer oracle.
private def late := replaceByte nullable 352 0
private def damaged := replaceByte nullable 4 0
private def badBounds := replaceByte damaged 666 12

private def physical : Scan.Schema String Unit :=
  ⟨2, fun i => (if i.val = 0 then "payload" else "number", ())⟩
private def partitions : PartitionSchema Unit := ⟨#[⟨"year", (), .asNull⟩]⟩
private def convert : Convert Cell Unit := fun _ text =>
  match text.toInt? with
  | some value => if -(2 ^ 31) ≤ value ∧ value < 2 ^ 31 then .ok (Int32.ofInt value) else .error ()
  | none => .error ()

private def query : Query partitions :=
  ⟨fun row => (row (0 : Fin 1)).map (fun year => decide (7 ≤ year.toInt)), ⟨1, .lt, 0⟩⟩

private def projection : Scan.Projection (partitions.extend physical) :=
  Scan.Projection.ofArray (#[2, 0, 2] : Array (Fin 3))

private def admission : Inventory.Limits := ⟨16, 128⟩

private def paths := ["year=9/z.parquet", "year=7/empty.parquet", "year=%37/a.parquet", "_SUCCESS",
  "year=2/rejected.parquet", "year=%37/a.parquet"]

private def lookup : String → Except String Bytes
  | "year=7/empty.parquet" => .ok empty
  | "year=7/late.parquet" => .ok late
  | "year=7/damaged.parquet" => .ok damaged
  | "year=7/bad-bounds.parquet" => .ok badBounds
  | "year=%37/a.parquet" | "year=2/rejected.parquet" | "year=9/z.parquet" => .ok nullable
  | _ => .error "unavailable"

private def noRejectedLookup (path : String) : Except String Bytes :=
  if path = "year=2/rejected.parquet" then .error "rejected lookup" else lookup path

private structure Observed where
  batches : List Nat
  rows : List (List (Option Int32))
  outcome : Events.Termination (ReadError String)
  deriving DecidableEq

private def observe {output : Scan.Schema String Unit}
    (trace : Events.Trace output Cell (ReadError String)) : Observed :=
  ⟨trace.batches.map (·.rowCount), trace.rows.map List.ofFn, trace.termination⟩

private def optimized (source : String → Except String Bytes) (listing : List String)
    (decision : Scan.Predicate partitions.toScan Cell := query.partition) :
    Except (Inventory.Error Unit) Observed :=
  (runOrdered query {} source decision projection admission {} convert listing).map observe

private def full (source : String → Except String Bytes) (listing : List String) :
    Except (Inventory.Error Unit) Observed :=
  (prepareOrderedInventory physical partitions admission {} convert listing).map
    fun files => observe (reference query {} source projection files)

private def rows (year : Int32) (payloads : List Int32) : List (List (Option Int32)) :=
  payloads.map fun value => [some year, some value, some year]

private def filtered (year : Int32) := rows year [11, 13, 31, 31]
private def cleanRows := filtered 7 ++ filtered 7 ++ filtered 9
private def lateRows := filtered 7 ++ filtered 7 ++ rows 7 [11, 13]

-- The two repeated literal paths sort first. The schema-only file adds no batch.
#guard (prepareOrderedInventory physical partitions admission {} convert paths).toOption.map
  (fun files => files.map (·.path.declared)) =
  some ["year=%37/a.parquet", "year=%37/a.parquet", "year=2/rejected.parquet",
    "year=7/empty.parquet", "year=9/z.parquet"]
#guard (optimized lookup paths).toOption =
  some ⟨[2, 0, 2, 2, 0, 2, 2, 0, 2], cleanRows, .eos⟩
#guard (full lookup paths).toOption =
  some ⟨[0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2], cleanRows, .eos⟩
#guard (optimized lookup ["year=7/empty.parquet"]).toOption =
  some ⟨[], [], .eos⟩
#guard (optimized lookup paths (fun _ => none)).toOption =
  some ⟨[2, 0, 2, 2, 0, 2, 0, 0, 0, 2, 0, 2], cleanRows, .eos⟩

private def noColumns : Scan.Projection (partitions.extend physical) := Scan.Projection.ofArray #[]

#guard ((runOrdered query {} lookup query.partition noColumns admission {} convert paths).map observe).toOption =
  some ⟨[2, 0, 2, 2, 0, 2, 2, 0, 2], List.replicate 12 [], .eos⟩

-- Without partition evidence there is no skip, even for a logical null.
#guard (optimized lookup ["unknown.parquet"]).toOption =
  some ⟨[], [], .readError (.open "unknown.parquet" (.input (.lookup "unavailable")))⟩
#guard match optimized lookup ["_SUCCESS", "../bad.parquet", "year=%37/a.parquet"] with
  | .error (.entry 1 (.relativePath "../bad.parquet" .invalidSegment)) => true
  | _ => false

-- Supplying a failing lookup only for a rejected file leaves the optimized run unchanged.
-- This control is outside the rejected-file EOF premise.
#guard (optimized noRejectedLookup paths).toOption = (optimized lookup paths).toOption
#guard (full noRejectedLookup paths).toOption.map Observed.outcome =
  some (.readError (.open "year=2/rejected.parquet" (.input (.lookup "rejected lookup"))))

private def latePaths := "year=7/late.parquet" :: paths
private def sourceError (path : String) (group : Nat) : Events.Termination (ReadError String) :=
  .readError (.source path (.decode group (.profile (.page (.header (.missingField 1))))))

#guard (optimized lookup latePaths).toOption =
  some ⟨[2, 0, 2, 2, 0, 2, 2, 0], lateRows, sourceError "year=7/late.parquet" 3⟩
#guard (full lookup latePaths).toOption.map (fun result => (result.rows, result.outcome)) =
  some (lateRows, sourceError "year=7/late.parquet" 3)

-- A skipped damaged group is outside the bounds/decode premise. Ineligible
-- bounds keep that same group and expose its original failure.
#guard (optimized lookup ["year=7/damaged.parquet"]).toOption =
  some ⟨[2, 0, 2], filtered 7, .eos⟩
#guard (optimized lookup ["year=7/bad-bounds.parquet"]).toOption =
  some ⟨[], [], sourceError "year=7/bad-bounds.parquet" 0⟩

#print axioms run_eq_retained
#print axioms run_equivalent
#print axioms runOrdered_collect_eq_reference

private def emit (label : String) (result : Except (Inventory.Error Unit) Observed) : IO Unit :=
  match result with
  | .error reason => throw (IO.userError (reprStr reason))
  | .ok observed =>
    for row in observed.rows do
      IO.println ("hive-query\t" ++ label ++ "\t" ++ "\t".intercalate
        (row.map fun value => (value.map toString).getD "null"))

public def main : IO Unit := do
  emit "clean" (optimized lookup paths)
  emit "late" (optimized lookup latePaths)

end Silmaril.Formats.Hive.Manifest.FlatInt32Query

public def main : IO Unit := Silmaril.Formats.Hive.Manifest.FlatInt32Query.main
