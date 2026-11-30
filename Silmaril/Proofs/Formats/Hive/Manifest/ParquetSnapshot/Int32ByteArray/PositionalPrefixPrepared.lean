module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.PositionalPrefix.Prepared.Defs
import all Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.PositionalPrefix.Prepared.Defs
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.PositionalPrefix.Thms
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.Thms
import Silmaril.Formats.Hive.ParquetScan.Thms
import Silmaril.Formats.Parquet.Reader.Thms

public section

namespace Silmaril.Proofs.Formats.Hive.Manifest.PositionalPrefix.Prepared

open Silmaril.Relational Silmaril.Formats Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open Hive Manifest PositionalPrefix.Prepared
open TypedPartitions (PartitionSchema)
open Int32ByteArrayGroup (Field)
open Int32ByteArrayGroup.File (Kind Value)
open PartitionPath.Positional (Encoding)

variable {Failure : Type} {int32 byteArray : Field} {partitions : PartitionSchema Kind}
variable {limits : Int32ByteArrayGroup.File.Limits} {lookup : String → Except Failure Bytes}
variable {maxCheckGroups : Nat}
variable {admission : Inventory.Limits} {maxDirectoryBytes : Nat} {encoding : Encoding}
variable {options : PartitionPath.Options} {listing : List String}

theorem paths_eq (checked : Checked int32 byteArray partitions admission maxDirectoryBytes encoding
    options listing limits lookup maxCheckGroups) :
    checked.paths = listing.filter Inventory.isDataPath := by
  simpa only [Checked.paths, List.map_map, Function.comp_def] using
    PositionalPrefix.prepare_paths admission maxDirectoryBytes encoding options checked.admitted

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

theorem run_eq_scan (checked : Checked int32 byteArray partitions admission maxDirectoryBytes encoding
    options listing limits lookup maxCheckGroups)
    (projection : Scan.Projection (partitions.extend (Int32ByteArrayGroup.File.schema int32 byteArray)))
    (keep : Scan.Predicate partitions.toScan Value) :
    Except.ok (checked.run projection keep) =
      PositionalPrefix.scan admission maxDirectoryBytes encoding options listing limits lookup projection keep := by
  rw [PositionalPrefix.scan, checked.admitted]
  simp only [Except.map, Checked.run, ParquetScan.assembleTR_eq, Manifest.scan, assemble_map]
  apply congrArg Except.ok
  exact ParquetScan.assemble_congr _ _ _ (fun entry _ => entry_scan_eq entry projection keep)

theorem prepare_run_eq_scan (admission : Inventory.Limits) (maxDirectoryBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (listing : List String)
    (limits : Int32ByteArrayGroup.File.Limits) (lookup : String → Except Failure Bytes) (maxCheckGroups : Nat)
    (projection : Scan.Projection (partitions.extend (Int32ByteArrayGroup.File.schema int32 byteArray)))
    (keep : Scan.Predicate partitions.toScan Value) :
    (PositionalPrefix.Prepared.prepare int32 byteArray partitions admission maxDirectoryBytes encoding
      options listing limits lookup maxCheckGroups).map (fun checked => checked.run projection keep) =
      PositionalPrefix.scan admission maxDirectoryBytes encoding options listing limits lookup projection keep := by
  cases captured : PositionalPrefix.Prepared.prepare int32 byteArray partitions admission maxDirectoryBytes
      encoding options listing limits lookup maxCheckGroups with
  | ok checked => exact run_eq_scan checked projection keep
  | error cause =>
    unfold PositionalPrefix.Prepared.prepare at captured
    split at captured
    · rename_i reason rejected
      cases captured
      simp [PositionalPrefix.scan, rejected, Except.map]
    · contradiction

end Silmaril.Proofs.Formats.Hive.Manifest.PositionalPrefix.Prepared
