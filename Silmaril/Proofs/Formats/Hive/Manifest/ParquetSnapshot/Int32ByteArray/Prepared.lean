module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.Prepared.Defs
import all Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.Prepared.Defs
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.Thms
import Silmaril.Formats.Hive.ParquetScan.Thms
import Silmaril.Formats.Parquet.Reader.Thms

public section

namespace Silmaril.Proofs.Formats.Hive.Manifest.Int32ByteArray.Prepared

open Silmaril.Relational Silmaril.Formats Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open Hive Manifest Int32ByteArray.Prepared
open TypedPartitions (PartitionSchema)
open Int32ByteArrayGroup (Field)
open Int32ByteArrayGroup.File (Kind Value)

variable {Failure : Type} {int32 byteArray : Field} {partitions : PartitionSchema Kind}
variable {limits : Int32ByteArrayGroup.File.Limits} {lookup : String → Except Failure Bytes}
variable {maxCheckGroups : Nat} {inventory : AdmissionResult partitions}

theorem paths_eq (checked : Checked int32 byteArray partitions limits lookup maxCheckGroups inventory)
    {paths : List String} (ordered : ∀ {files}, inventory = .ok files → files.map (·.path.declared) = paths) :
    checked.paths = paths := by
  simpa only [Checked.paths, List.map_map, Function.comp_def] using ordered checked.admitted

private theorem entry_open (entry : Entry limits int32 byteArray partitions lookup maxCheckGroups) :
    int32ByteArraySnapshotOpener limits int32 byteArray partitions lookup entry.file.path.declared =
      entry.result :=
  (int32ByteArraySnapshotOpener_congr_lookup limits int32 byteArray partitions entry.captured).trans entry.opened

private theorem readFile_eof {opened : Opened Nat (Int32ByteArrayGroup.File.schema int32 byteArray)
    Value (Int32ByteArray.Error Failure)}
    (full : opened.fuel = opened.source.groups.length + 1)
    (verified : Reader.groupsFinish opened.source.readGroup opened.source.groups = true) :
    (ParquetScan.readFile opened.source opened.fuel).termination = .eos := by
  rw [full]
  have equal := (ParquetScan.readFile_eq_reader opened.source (opened.source.groups.length + 1)).symm.trans
    (Reader.readAll_opened opened.source)
  have traces := Except.ok.inj equal
  injection traces with schemaEq traceEq
  rw [traceEq]
  exact Reader.groupsFinish_eof opened.source.readGroup opened.source.groups verified

private theorem entry_scan_eq (entry : Entry limits int32 byteArray partitions lookup maxCheckGroups)
    (projection : Scan.Projection (partitions.extend (Int32ByteArrayGroup.File.schema int32 byteArray)))
    (keep : Scan.Predicate partitions.toScan Value) :
    entry.scan projection keep =
      scanFile (int32ByteArraySnapshotOpener limits int32 byteArray partitions lookup)
        projection keep entry.file := by
  by_cases skip : entry.canSkip keep = true
  · have flags := skip
    simp only [Entry.canSkip, Bool.and_eq_true, beq_iff_eq] at flags
    have certified : certify maxCheckGroups entry.result = true := entry.verified.trans flags.2
    cases opened : entry.result with
    | error reason => simp [opened, certify] at certified
    | ok source =>
      have bound := (entry_open entry).trans opened
      have full := (int32ByteArraySnapshotOpener_fullConsumption limits int32 byteArray partitions lookup bound).1
      simp only [opened, certify, Bool.and_eq_true] at certified
      have eof := readFile_eof full certified.2
      simp [Entry.scan, skip, scanFile, bound, ParquetScan.scanPartition, ParquetScan.assemble, eof, flags.1]
  · simp [Entry.scan, skip, scanFile, ← entry_open entry]

private theorem assemble_map {A B : Type} {output : Scan.Schema String Kind} {Error : Type}
    (trace : B → Events.Trace output Value Error) (f : A → B) (items : List A) :
    ParquetScan.assemble trace (items.map f) = ParquetScan.assemble (trace ∘ f) items := by
  induction items with
  | nil => rfl
  | cons item rest ih => simp only [List.map_cons, ParquetScan.assemble, Function.comp_apply, ih]

theorem run_eq_scan (checked : Checked int32 byteArray partitions limits lookup maxCheckGroups inventory)
    (projection : Scan.Projection (partitions.extend (Int32ByteArrayGroup.File.schema int32 byteArray)))
    (keep : Scan.Predicate partitions.toScan Value) :
    Except.ok (checked.run projection keep) =
      inventory.map (Manifest.scan (int32ByteArraySnapshotOpener limits int32 byteArray partitions lookup)
        projection keep) := by
  conv =>
    rhs
    rw [checked.admitted]
  simp only [Except.map, Checked.run, ParquetScan.assembleTR_eq, Manifest.scan, assemble_map]
  apply congrArg Except.ok
  exact ParquetScan.assemble_congr _ _ _ (fun entry _ => entry_scan_eq entry projection keep)

theorem prepare_run_eq_scan (limits : Int32ByteArrayGroup.File.Limits) (lookup : String → Except Failure Bytes)
    (maxCheckGroups : Nat) (inventory : AdmissionResult partitions)
    (projection : Scan.Projection (partitions.extend (Int32ByteArrayGroup.File.schema int32 byteArray)))
    (keep : Scan.Predicate partitions.toScan Value) :
    (Int32ByteArray.Prepared.prepare int32 byteArray partitions limits lookup maxCheckGroups inventory).map
      (fun checked => checked.run projection keep) =
      inventory.map (Manifest.scan (int32ByteArraySnapshotOpener limits int32 byteArray partitions lookup)
        projection keep) := by
  cases captured : Int32ByteArray.Prepared.prepare int32 byteArray partitions limits lookup maxCheckGroups
      inventory with
  | ok checked => exact run_eq_scan checked projection keep
  | error cause =>
    unfold Int32ByteArray.Prepared.prepare at captured
    split at captured
    · cases captured
      rfl
    · contradiction

end Silmaril.Proofs.Formats.Hive.Manifest.Int32ByteArray.Prepared
