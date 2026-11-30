module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Query.Prepared.Defs
import all Silmaril.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Query.Prepared.Defs
import all Silmaril.Proofs.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Query
import Silmaril.Formats.Hive.Manifest.Inventory.Ordered.Thms
import Silmaril.Formats.Hive.ParquetScan.Thms
import Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation.Thms
import Silmaril.Formats.Arrow.Events.Thms

public section

namespace Silmaril.Proofs.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Prepared

open Silmaril.Relational Silmaril.Formats Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open Silmaril.Formats.Hive Silmaril.Formats.Hive.Manifest Silmaril.Formats.Hive.Manifest.FlatInt32Query
open Silmaril.Formats.Hive.Manifest.FlatInt32Query.Prepared
open TypedPartitions (PartitionSchema Convert)
open Snapshot.FlatInt32
open Snapshot.FlatInt32.Pruning (Comparison)

variable {physical : Scan.Schema String Unit} {partitions : PartitionSchema Unit}
variable {limits : Pruning.Validation.Limits} {column : Fin physical.width}
variable {lookup : String → Except Unit Bytes}

theorem prepare_files_eq_reference {AdmissionFailure : Type} (limits : Pruning.Validation.Limits)
    (physical : Scan.Schema String Unit) (partitions : PartitionSchema Unit)
    (column : Fin physical.width) (lookup : String → Except Unit Bytes) (admission : Inventory.Limits)
    (options : PartitionPath.Options) (convert : Convert Cell AdmissionFailure) (listing : List String) :
    (prepare limits physical partitions column lookup admission options convert listing).map Checked.files =
      (prepareInventoryReference physical partitions admission options convert listing).map Inventory.orderFiles := by
  rw [FlatInt32Query.Prepared.prepare, prepareOrderedInventory_eq_reference physical partitions admission options convert listing]
  cases prepareInventoryReference physical partitions admission options convert listing <;>
    simp [Except.map, Checked.files, List.map_map, Function.comp_def]

private theorem retainedEntry (entry : Entry limits physical partitions column lookup)
    (partition : Scan.Predicate partitions.toScan Cell) (comparison : Comparison) (value : Int32)
    (projection : Scan.Projection (partitions.extend physical)) :
    let query : Query partitions := ⟨partition, ⟨column.val, comparison, value⟩⟩
    let pruned := (scanFile (fun _ => entry.source.openFor comparison value) (Scan.Projection.id _)
      (fun _ => some true) entry.file).scan projection query.predicate
    let full := (scanFile (flatInt32SnapshotOpener limits.reader lookup) (Scan.Projection.id _)
      (fun _ => some true) entry.file).scan projection query.predicate
    pruned.rows = full.rows ∧ pruned.termination = full.termination := by
  dsimp only
  cases admitted : entry.source with
  | full result opened =>
    simp [scanFile, Source.openFor, opened]
  | checked bytes found artifact eof verified =>
    obtain ⟨snapshot, decode, opened, bound, selected⟩ := artifact.prunedSource_spec comparison value
    let query : Query partitions := ⟨partition, ⟨column.val, comparison, value⟩⟩
    have sameOpen : prunedOpener (physical := physical) query limits.reader lookup entry.file.path.declared =
        entry.source.openFor comparison value := by
      simp [prunedOpener, query, found, opened, bound, admitted, Source.openFor, selected]
    have agrees := retainedFile query limits.reader lookup projection entry.file (fun wire s d h => by
      have sameBytes := Except.ok.inj (found.symm.trans h)
      subst wire
      exact artifact.inputSound comparison value s d)
    simpa only [scanFile, sameOpen, admitted, query] using agrees

private theorem source_eof {path : String} (source : Source limits physical column lookup path)
    (exhausted : source.reachesEOF = true) :
    SnapshotReachesEOF limits.reader.snapshot (fun key => (lookup key).mapError Error.lookup)
      (Snapshot.FlatInt32.bind limits.reader physical) path := by
  cases source with
  | checked bytes found artifact eof verified =>
    refine ⟨bytes, ?_, artifact.checkEOF_sound (verified.trans exhausted)⟩
    simp [found, Except.mapError]
  | full result opened => simp [Source.reachesEOF] at exhausted

private theorem assemble_map {A B : Type} {output : Scan.Schema String Unit}
    (trace : B → Events.Trace output Cell (ReadError Unit)) (f : A → B) (items : List A) :
    ParquetScan.assemble trace (items.map f) = ParquetScan.assemble (trace ∘ f) items := by
  induction items with
  | nil => rfl
  | cons item rest ih => simp only [List.map_cons, ParquetScan.assemble, Function.comp_apply, ih]

theorem run_equivalent (prepared : Checked limits physical partitions column lookup)
    (partition decision : Scan.Predicate partitions.toScan Cell)
    (comparison : Comparison) (value : Int32)
    (projection : Scan.Projection (partitions.extend physical)) :
    let query : Query partitions := ⟨partition, ⟨column.val, comparison, value⟩⟩
    Events.EventStream.Equivalent
      (.ok ⟨projection.schema, prepared.run partition decision comparison value projection⟩)
      (.ok ⟨projection.schema, reference query limits.reader lookup projection prepared.files⟩) := by
  dsimp only
  apply Events.EventStream.equivalent_open_iff.mpr
  unfold Checked.run reference scan
  dsimp only
  rw [ParquetScan.assembleTR_eq, Checked.files, assemble_map]
  erw [ParquetScan.assemble_scan, ParquetScan.assemble_scan]
  apply ParquetScan.assemble_observation_of_mem
  intro entry _
  by_cases skip : entry.canSkip partition decision = true
  · have authorized := skip
    simp only [Entry.canSkip, Bool.and_eq_true, beq_iff_eq] at authorized
    let query : Query partitions := ⟨partition, ⟨column.val, comparison, value⟩⟩
    have reject : (query.partition entry.file.cells).getD false = false := by
      simp [query, authorized.2.2]
    have full := rejectedFile query limits.reader lookup projection entry.file
      reject (source_eof _ authorized.2.1)
    simp only [skip]
    exact ⟨full.1.symm, full.2.symm⟩
  · simp only [skip]
    exact retainedEntry entry partition comparison value projection

end Silmaril.Proofs.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Prepared
