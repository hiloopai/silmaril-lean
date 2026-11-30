module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Query.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation.Defs
import all Silmaril.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Defs

/-! Reusable row-group admission for the immutable ordered Hive query. -/

public section

namespace Silmaril.Formats.Hive.Manifest.FlatInt32Query.Prepared

open Silmaril.Relational Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open TypedPartitions (PartitionSchema Convert)
open Snapshot.FlatInt32
open Snapshot.FlatInt32.Pruning (Comparison)

variable {physical : Scan.Schema String Unit} {partitions : PartitionSchema Unit}
variable {limits : Pruning.Validation.Limits} {column : Fin physical.width}
variable {lookup : String → Except Unit Bytes}

private abbrev OpenResult (physical : Scan.Schema String Unit) :=
  Except Pruning.Validation.ReadError (Opened Nat physical Cell Pruning.Validation.ReadError)

private inductive Source (limits : Pruning.Validation.Limits) (physical : Scan.Schema String Unit)
    (column : Fin physical.width) (lookup : String → Except Unit Bytes) (path : String) where
  | checked (bytes : Bytes) (found : lookup path = .ok bytes)
      (value : Pruning.Validation.Checked limits physical bytes column)
      (eof : Bool) (verified : value.checkEOF = eof)
  | full (result : OpenResult physical)
      (opened : flatInt32SnapshotOpener limits.reader lookup path = result)

private structure Entry (limits : Pruning.Validation.Limits) (physical : Scan.Schema String Unit)
    (partitions : PartitionSchema Unit) (column : Fin physical.width)
    (lookup : String → Except Unit Bytes) where
  file : File partitions Cell
  source : Source limits physical column lookup file.path.declared

private def prepareSource (limits : Pruning.Validation.Limits) (physical : Scan.Schema String Unit)
    (column : Fin physical.width) (lookup : String → Except Unit Bytes) (path : String) :
    Source limits physical column lookup path :=
  match found : lookup path with
  | .error cause => .full (.error (.input (.lookup cause))) (by
      simp [flatInt32SnapshotOpener, snapshotOpener, found, Except.mapError])
  | .ok bytes =>
    match Pruning.Validation.validate limits physical bytes column with
    | .ok artifact =>
      let eof := artifact.checkEOF
      .checked bytes found artifact eof rfl
    | .error _ => .full (flatInt32SnapshotOpener limits.reader (fun _ => .ok bytes) path) (by
        simp [flatInt32SnapshotOpener, snapshotOpener, found])

private def Source.openFor {path : String} (source : Source limits physical column lookup path)
    (comparison : Comparison) (value : Int32) : OpenResult physical :=
  match source with
  | .checked _ _ artifact _ _ =>
    let selected := artifact.prunedSource comparison value
    .ok ⟨selected, selected.groups.length + 1⟩
  | .full result _ => result

private def Source.reachesEOF {path : String} (source : Source limits physical column lookup path) : Bool :=
  match source with
  | .checked _ _ _ eof _ => eof
  | .full _ _ => false

private def Entry.canSkip (entry : Entry limits physical partitions column lookup)
    (partition decision : Scan.Predicate partitions.toScan Cell) : Bool :=
  decision entry.file.cells == some false &&
    (entry.source.reachesEOF && partition entry.file.cells == some false)

/-- An immutable ordered list of file occurrences and captured reader sources.
Each source is bound to the original literal path under the supplied lookup. -/
structure Checked (limits : Pruning.Validation.Limits) (physical : Scan.Schema String Unit)
    (partitions : PartitionSchema Unit) (column : Fin physical.width)
    (lookup : String → Except Unit Bytes) where
  private mk ::
  private entries : List (Entry limits physical partitions column lookup)

def Checked.files (prepared : Checked limits physical partitions column lookup) :
    List (File partitions Cell) :=
  prepared.entries.map (·.file)

/-- Admit the listing in stable order, resolve every data occurrence and
record whether its group artifact establishes full-reader EOF. If group
validation fails, keep the original full opener's result. -/
def prepare {AdmissionFailure : Type} (limits : Pruning.Validation.Limits) (physical : Scan.Schema String Unit)
    (partitions : PartitionSchema Unit) (column : Fin physical.width)
    (lookup : String → Except Unit Bytes) (admission : Inventory.Limits)
    (options : PartitionPath.Options) (convert : Convert Cell AdmissionFailure) (listing : List String) :
    Except (Inventory.Error AdmissionFailure) (Checked limits physical partitions column lookup) :=
  (prepareOrderedInventory physical partitions admission options convert listing).map fun files =>
    ⟨files.map fun file => ⟨file, prepareSource limits physical column lookup file.path.declared⟩⟩

/-- Skip an occurrence only when both partition decisions are explicitly
false and the captured source has checked EOF. Keep the ordinary reader
path for all other occurrences. -/
def Checked.run (prepared : Checked limits physical partitions column lookup)
    (partition decision : Scan.Predicate partitions.toScan Cell)
    (comparison : Comparison) (value : Int32)
    (projection : Scan.Projection (partitions.extend physical)) :
    Events.Trace projection.schema Cell (ReadError Unit) :=
  let query : Query partitions := ⟨partition, ⟨column.val, comparison, value⟩⟩
  let trace := ParquetScan.assembleTR (fun entry =>
    if entry.canSkip partition decision then ⟨[], .eos⟩
    else scanFile (fun _ => entry.source.openFor comparison value)
      (Scan.Projection.id _) (fun _ => some true) entry.file) prepared.entries
  trace.scan projection query.predicate

end Silmaril.Formats.Hive.Manifest.FlatInt32Query.Prepared
