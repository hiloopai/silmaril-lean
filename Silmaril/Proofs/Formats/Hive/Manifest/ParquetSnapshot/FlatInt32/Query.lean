module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Query.Defs
import all Silmaril.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import Silmaril.Formats.Hive.Manifest.Inventory.Ordered.Thms
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Scan.Thms
import Silmaril.Formats.Hive.Manifest.Pruning.Thms
import Silmaril.Formats.Hive.ParquetScan.Thms
import Silmaril.Formats.Hive.TypedPartitions.Thms
import Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Thms
import Silmaril.Formats.Arrow.Events.Thms
import Silmaril.Semantics.Relational.Scan.Thms

public section

namespace Silmaril.Proofs.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32

open Silmaril.Relational Silmaril.Formats Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open Silmaril.Formats.Hive Silmaril.Formats.Hive.Manifest Silmaril.Formats.Hive.Manifest.FlatInt32Query
open TypedPartitions (PartitionSchema Convert extendRow)
open Snapshot.FlatInt32 (Cell Limits Error)

variable {physical : Scan.Schema String Unit} {partitions : PartitionSchema Unit}
variable {Failure AdmissionFailure : Type}

private theorem scan_extended (query : Query partitions)
    (projection : Scan.Projection (partitions.extend physical)) (cells : Scan.Row partitions.toScan Cell)
    (rows : Scan.Table physical Cell) :
    projection.scan query.predicate (rows.map (fun row => extendRow row cells)) =
      if (query.partition cells).getD false then
        (Scan.select (query.data.predicate physical) rows).map
          (fun row => projection.projectRow (extendRow row cells))
      else [] := by
  cases part : query.partition cells with
  | none =>
    simp [Scan.Projection.scan, Scan.Projection.project, Scan.select, List.filter_map,
      Function.comp_def, Query.predicate, part]
  | some result =>
    cases result <;>
      simp [Scan.Projection.scan, Scan.Projection.project, Scan.select, List.filter_map,
        Function.comp_def, Query.predicate, part, List.map_map]

private theorem projectColumns_id {s : Scan.Schema String Unit} (batch : Events.Batch s Cell) :
    (Scan.Projection.id s).projectColumns batch = batch := by
  cases batch
  rfl

private def tag (path : String) : Events.Termination Failure → Events.Termination (FileError Failure)
  | .eos => .eos
  | .closed => .closed
  | .readError reason => .readError (.source path reason)
  | .closeError reason => .closeError (.source path reason)

private theorem openedFile {Group : Type} (opener : Opener Group physical Cell Failure)
    (file : File partitions Cell) {opened : Opened Group physical Cell Failure}
    (accepted : opener file.path.declared = .ok opened) :
    let trace := ParquetScan.readFile opened.source opened.fuel
    let result := scanFile opener (Scan.Projection.id (partitions.extend physical))
      (fun _ => some true) file
    result.rows = trace.rows.map (fun row => extendRow row file.cells) ∧
      result.termination = tag file.path.declared trace.termination := by
  dsimp only
  have single (trace : Events.Trace physical Cell Failure) : ParquetScan.assemble id [trace] = trace := by
    cases trace with
    | mk batches outcome => cases outcome <;> simp [ParquetScan.assemble]
  have columns (batches : List (Events.Batch (partitions.extend physical) Cell)) :
      batches.map (Scan.Projection.id (partitions.extend physical)).projectColumns = batches :=
    (List.map_congr_left (fun batch _ => projectColumns_id batch)).trans (List.map_id batches)
  simp only [scanFile, accepted, ParquetScan.scanPartition, single, Option.getD_some, ite_true]
  refine ⟨?_, rfl⟩
  erw [columns]
  exact ParquetScan.rows_extendTrace _ file.cells

private theorem retainedFile (query : Query partitions) (limits : Limits)
    (lookup : String → Except Failure Bytes)
    (projection : Scan.Projection (partitions.extend physical)) (file : File partitions Cell)
    (sound : ∀ bytes snapshot decode, lookup file.path.declared = .ok bytes →
      Snapshot.check (Failure := Error Failure) limits.snapshot bytes = .ok snapshot →
      Snapshot.FlatInt32.bind (InputFailure := Failure) limits physical snapshot.metadata = .ok decode →
      query.data.Sound (query.data.bounds limits snapshot) (snapshot.source decode)) :
    let pruned := (scanFile (prunedOpener query limits lookup) (Scan.Projection.id _)
      (fun _ => some true) file).scan projection query.predicate
    let full := (scanFile (flatInt32SnapshotOpener limits lookup) (Scan.Projection.id _)
      (fun _ => some true) file).scan projection query.predicate
    pruned.rows = full.rows ∧ pruned.termination = full.termination := by
  cases found : lookup file.path.declared with
  | error cause =>
    simp [prunedOpener, flatInt32SnapshotOpener, snapshotOpener, found, Except.mapError, scanFile]
  | ok bytes =>
    cases checked : Snapshot.check (Failure := Error Failure) limits.snapshot bytes with
    | error cause =>
      simp [prunedOpener, flatInt32SnapshotOpener, snapshotOpener, found, Except.mapError,
        Snapshot.openSource, checked, Except.map, scanFile]
    | ok snapshot =>
      cases bound : Snapshot.FlatInt32.bind (InputFailure := Failure) limits physical snapshot.metadata with
      | error cause =>
        simp [prunedOpener, flatInt32SnapshotOpener, snapshotOpener, found, Except.mapError,
          Snapshot.openSource, checked, bound, Except.map, scanFile]
      | ok decode =>
        let pruned := query.data.pruneSource limits snapshot decode
        let full := snapshot.source decode
        have openedPruned : prunedOpener query limits lookup file.path.declared =
            .ok (⟨pruned, pruned.groups.length + 1⟩ : Opened Nat physical Cell _) := by
          simp [prunedOpener, found, checked, bound, pruned]
        have openedFull : flatInt32SnapshotOpener limits lookup file.path.declared =
            .ok (⟨full, full.groups.length + 1⟩ : Opened Nat physical Cell _) := by
          simp [flatInt32SnapshotOpener, snapshotOpener, found, Except.mapError, Snapshot.openSource,
            checked, bound, Except.map, full]
        have hPruned := openedFile _ file openedPruned
        have hFull := openedFile _ file openedFull
        let p := ParquetScan.readFile pruned (pruned.groups.length + 1)
        let f := ParquetScan.readFile full (full.groups.length + 1)
        have agrees : Events.EventStream.Equivalent
            (.ok ⟨physical, p.scan (Scan.Projection.id _) (query.data.predicate physical)⟩)
            (.ok ⟨physical, f.scan (Scan.Projection.id _) (query.data.predicate physical)⟩) :=
          query.data.scanPruned_equivalent limits snapshot decode Scan.Projection.id
            (sound bytes snapshot decode found checked bound)
        obtain ⟨observed, outcome⟩ := Events.EventStream.equivalent_open_iff.mp agrees
        simp only [Events.Trace.termination_scan] at outcome
        have selected : Scan.select (query.data.predicate physical) p.rows =
            Scan.select (query.data.predicate physical) f.rows := by
          erw [Events.Trace.rows_scan, Events.Trace.rows_scan] at observed
          simpa [Scan.Projection.scan] using observed
        dsimp only at hPruned hFull ⊢
        refine ⟨?_, ?_⟩
        · erw [Events.Trace.rows_scan, Events.Trace.rows_scan, hPruned.1, hFull.1,
            scan_extended, scan_extended, selected]
        · exact hPruned.2.trans ((congrArg (tag file.path.declared) outcome).trans hFull.2.symm)

private theorem rejectedFile (query : Query partitions) (limits : Limits)
    (lookup : String → Except Failure Bytes)
    (projection : Scan.Projection (partitions.extend physical)) (file : File partitions Cell)
    (reject : (query.partition file.cells).getD false = false)
    (clean : SnapshotReachesEOF limits.snapshot (fun path => (lookup path).mapError Error.lookup)
      (Snapshot.FlatInt32.bind limits physical) file.path.declared) :
    let full := (scanFile (flatInt32SnapshotOpener limits lookup) (Scan.Projection.id _)
      (fun _ => some true) file).scan projection query.predicate
    full.rows = [] ∧ full.termination = .eos := by
  have eof : (scanFile (flatInt32SnapshotOpener limits lookup) (Scan.Projection.id
      (partitions.extend physical)) (fun _ => some true) file).termination = .eos :=
    scanFile_eof_of_snapshot limits.snapshot _ _ _ _ file clean
  cases opened : flatInt32SnapshotOpener (physical := physical) limits lookup file.path.declared with
  | error cause => simp [scanFile, opened] at eof
  | ok source =>
    have rows := (openedFile _ file opened).1
    dsimp only
    refine ⟨?_, eof⟩
    erw [Events.Trace.rows_scan, rows, scan_extended]
    simp only [reject, Bool.false_eq_true, ite_false]
    rfl

theorem run_equivalent (query : Query partitions) (limits : Limits) (lookup : String → Except Failure Bytes)
    (decision : Scan.Predicate partitions.toScan Cell)
    (projection : Scan.Projection (partitions.extend physical)) (files : List (File partitions Cell))
    (partitionSound : PartitionSound query limits lookup decision files physical)
    (boundsSound : BoundsSound query limits lookup decision files physical) :
    Events.EventStream.Equivalent (.ok ⟨projection.schema, run query limits lookup decision projection files⟩)
      (.ok ⟨projection.schema, reference query limits lookup projection files⟩) := by
  apply Events.EventStream.equivalent_open_iff.mpr
  unfold run reference scanSkippingRejected scan
  erw [ParquetScan.assemble_scan, ParquetScan.assemble_scan]
  apply ParquetScan.assemble_observation_of_mem
  intro file mem
  by_cases rejected : decision file.cells = some false
  · have h := rejectedFile query limits lookup projection file
      (partitionSound.rejects file mem rejected) (partitionSound.exhausted file mem rejected)
    simp only [scanFileSkippingRejected, keepFile, rejected, Option.getD_some, Bool.false_eq_true, ite_false]
    exact ⟨h.1.symm, h.2.symm⟩
  · have kept : (decision file.cells).getD true = true := by
      cases value : decision file.cells with
      | none => rfl
      | some flag => cases flag <;> simp_all
    simp only [scanFileSkippingRejected, keepFile, Option.getD_some, kept, ite_true]
    exact retainedFile query limits lookup projection file (boundsSound file mem kept)

theorem runOrdered_collect_eq_reference (query : Query partitions) (limits : Limits)
    (lookup : String → Except Failure Bytes) (decision : Scan.Predicate partitions.toScan Cell)
    (projection : Scan.Projection (partitions.extend physical)) (admission : Inventory.Limits)
    (options : PartitionPath.Options) (convert : Convert Cell AdmissionFailure) (listing : List String)
    (sound : ∀ files, prepareOrderedInventory physical partitions admission options convert listing = .ok files →
      PartitionSound query limits lookup decision files physical ∧
      BoundsSound query limits lookup decision files physical) :
    (runOrdered query limits lookup decision projection admission options convert listing).map
      Events.Trace.collect =
    (prepareInventoryReference physical partitions admission options convert listing).map
      (fun files => (reference query limits lookup projection (Inventory.orderFiles files)).collect) := by
  have ordered := prepareOrderedInventory_eq_reference physical partitions admission options convert listing
  have referenceOrdered :
      (prepareOrderedInventory physical partitions admission options convert listing).map
          (fun files => (reference query limits lookup projection files).collect) =
        (prepareInventoryReference physical partitions admission options convert listing).map
          (fun files => (reference query limits lookup projection (Inventory.orderFiles files)).collect) := by
    rw [ordered]
    cases prepareInventoryReference physical partitions admission options convert listing <;> rfl
  rw [← referenceOrdered, runOrdered]
  cases admitted : prepareOrderedInventory physical partitions admission options convert listing with
  | error reason => rfl
  | ok files =>
    obtain ⟨partition, bounds⟩ := sound files admitted
    exact congrArg Except.ok (Except.ok.inj
      (run_equivalent query limits lookup decision projection files partition bounds))

end Silmaril.Proofs.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32
