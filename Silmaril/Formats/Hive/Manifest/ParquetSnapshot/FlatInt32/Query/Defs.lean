module

public import Silmaril.Formats.Hive.Manifest.Inventory.Ordered.Defs
public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Defs
public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Scan.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Defs

/-! File and row-group pruning for a partition predicate and a flat INT32 comparison. -/

@[expose] public section

namespace Silmaril.Formats.Hive.Manifest.FlatInt32Query

open Silmaril.Relational Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open TypedPartitions (PartitionSchema partitionCells physicalCells Convert)
open Snapshot.FlatInt32 (Cell Limits Error)

variable {physical : Scan.Schema String Unit} {partitions : PartitionSchema Unit}
variable {Failure AdmissionFailure : Type}

/-- Keep a row only when both predicates are true. The comparison sees the
physical input, and the partition predicate sees its nullable virtual cells. -/
structure Query (partitions : PartitionSchema Unit) where
  partition : Scan.Predicate partitions.toScan Cell
  data : Snapshot.FlatInt32.Pruning.Query

def Query.predicate (query : Query partitions) : Scan.Predicate (partitions.extend physical) Cell :=
  fun row =>
    match query.partition (partitionCells row) with
    | some true => query.data.predicate physical (physicalCells row)
    | result => result

/-- A partition decision authorizes skipping only with explicit false.
Unknown (including an absent or ineligible descriptor) leaves the file to
ordinary decoding and row filtering. -/
def keepFile (decision : Scan.Predicate partitions.toScan Cell) : Scan.Predicate partitions.toScan Cell :=
  fun cells => some ((decision cells).getD true)

abbrev ReadError (Failure : Type) := FileError (Snapshot.Error (Error Failure))

/-- The virtual cells are those of the admitted manifest. For every rejected
occurrence, the skip decision must reject its logical partition predicate.
Also require standalone EOF at that literal lookup key since a skipped
file has no observable lookup, open or decode outcome in the optimized scan. -/
structure PartitionSound (query : Query partitions) (limits : Limits)
    (lookup : String → Except Failure Bytes)
    (decision : Scan.Predicate partitions.toScan Cell) (files : List (File partitions Cell))
    (physical : Scan.Schema String Unit) : Prop where
  rejects : ∀ file ∈ files, decision file.cells = some false →
    (query.partition file.cells).getD false = false
  exhausted : ∀ file ∈ files, decision file.cells = some false →
    SnapshotReachesEOF limits.snapshot (fun path => (lookup path).mapError Error.lookup)
      (Snapshot.FlatInt32.bind limits physical) file.path.declared

/-- For each retained occurrence that opens, the original decoder would
successfully read omitted groups and their bounds contain all present values
of the physical predicate column. Retained group failures remain observable. -/
def BoundsSound (query : Query partitions) (limits : Limits)
    (lookup : String → Except Failure Bytes) (decision : Scan.Predicate partitions.toScan Cell)
    (files : List (File partitions Cell)) (physical : Scan.Schema String Unit) : Prop :=
  ∀ file ∈ files, (decision file.cells).getD true = true →
    ∀ bytes snapshot decode, lookup file.path.declared = .ok bytes →
      Snapshot.check (Failure := Error Failure) limits.snapshot bytes = .ok snapshot →
      Snapshot.FlatInt32.bind (InputFailure := Failure) limits physical snapshot.metadata = .ok decode →
      query.data.Sound (query.data.bounds limits snapshot) (snapshot.source decode)

def prunedOpener (query : Query partitions) (limits : Limits) (lookup : String → Except Failure Bytes) :
    Opener Nat physical Cell (Snapshot.Error (Error Failure)) := fun path =>
  match lookup path with
  | .error error => .error (.input (.lookup error))
  | .ok bytes =>
    match Snapshot.check limits.snapshot bytes with
    | .error error => .error error
    | .ok snapshot =>
      match Snapshot.FlatInt32.bind limits physical snapshot.metadata with
      | .error error => .error (.schema error)
      | .ok decode =>
        let source := query.data.pruneSource limits snapshot decode
        .ok ⟨source, source.groups.length + 1⟩

/-- Skip rejected occurrences before lookup, then skip excluding group
ordinals in opened files. Apply the full logical query to the surviving rows. -/
def run (query : Query partitions) (limits : Limits) (lookup : String → Except Failure Bytes)
    (decision : Scan.Predicate partitions.toScan Cell)
    (projection : Scan.Projection (partitions.extend physical)) (files : List (File partitions Cell)) :
    Events.Trace projection.schema Cell (ReadError Failure) :=
  (scanSkippingRejected (prunedOpener query limits lookup) (Scan.Projection.id _) (keepFile decision)
    files).scan projection query.predicate

/-- Full-reader reference with the same schema, open order and logical query. -/
def reference (query : Query partitions) (limits : Limits) (lookup : String → Except Failure Bytes)
    (projection : Scan.Projection (partitions.extend physical)) (files : List (File partitions Cell)) :
    Events.Trace projection.schema Cell (ReadError Failure) :=
  (scan (flatInt32SnapshotOpener limits lookup) (Scan.Projection.id _) (fun _ => some true)
    files).scan projection query.predicate

/-- Admit the caller's listing first and scan the stable ascending literal
path order. Admission preserves original listing errors. Repeated paths
remain separate occurrences. -/
def runOrdered (query : Query partitions) (limits : Limits) (lookup : String → Except Failure Bytes)
    (decision : Scan.Predicate partitions.toScan Cell)
    (projection : Scan.Projection (partitions.extend physical)) (admission : Inventory.Limits)
    (options : PartitionPath.Options) (convert : Convert Cell AdmissionFailure) (listing : List String) :
    Except (Inventory.Error AdmissionFailure) (Events.Trace projection.schema Cell (ReadError Failure)) :=
  (prepareOrderedInventory physical partitions admission options convert listing).map
    (run query limits lookup decision projection)

end Silmaril.Formats.Hive.Manifest.FlatInt32Query
