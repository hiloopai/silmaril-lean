module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Prepared.Defs
import all Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Prepared.Defs
import Silmaril.Formats.Hive.ParquetScan.Thms
import Silmaril.Formats.Hive.TypedPartitions.Thms
import Silmaril.Formats.Arrow.Events.Thms

public section

namespace Silmaril.Proofs.Formats.Hive.Manifest.Heterogeneous.Discovery.Prepared

open Silmaril.Relational Silmaril.Formats Silmaril.Formats.Arrow
open Hive Manifest Heterogeneous
open Silmaril.Formats.Hive.Manifest.Heterogeneous.Discovery
open Silmaril.Formats.Hive.Manifest.Heterogeneous.Discovery.Prepared
open Parquet.FlatProjection.Events (Kind Cell)
open TypedPartitions (partitionCells)

variable {schema : Schema} {options : PartitionPath.Options} {admission : Inventory.Limits}
variable {limits : Parquet.FlatProjection.Events.Limits} {maxCheckGroups : Nat}
variable {bytes : String → Bytes} {listing : List String}

private theorem groupsFinish_eof (physical : Parquet.FlatProjection.Events.Checked)
    (limits : Parquet.FlatProjection.Events.Limits) (groups : List Nat)
    (certified : Parquet.Reader.groupsFinish (physical.readGroup limits) groups = true) :
    (physical.traceGroups limits groups).termination = .eos := by
  induction groups with
  | nil => rfl
  | cons group rest ih =>
    cases decoded : physical.readGroup limits group with
    | error cause => simp [Parquet.Reader.groupsFinish, decoded] at certified
    | ok batch =>
      have tail : Parquet.Reader.groupsFinish (physical.readGroup limits) rest = true := by
        simpa [Parquet.Reader.groupsFinish, decoded] using certified
      simp [Parquet.FlatProjection.Events.Checked.traceGroups, decoded, ih tail]

private theorem termination_cast {s t : Scan.Schema String Kind} (same : s = t)
    (trace : Events.Trace s Cell Parquet.FlatProjection.Events.Error) :
    (cast (congrArg (fun physical => Events.Trace physical Cell Parquet.FlatProjection.Events.Error)
      same) trace).termination = trace.termination := by
  cases same
  rfl

private theorem certify_eof (bound : BoundFile schema)
    (certified : certify limits maxCheckGroups (.ok bound) = true) :
    (bound.trace limits).termination = .eos := by
  simp only [certify, Bool.and_eq_true] at certified
  rw [BoundFile.trace, termination_cast bound.schemaExact]
  exact groupsFinish_eof bound.physical limits bound.physical.indices certified.2

private theorem file_observation (file : Captured schema options limits maxCheckGroups bytes)
    (predicate decision : Scan.Predicate schema.partitions.toScan Cell)
    (projection : Scan.Projection schema.output) :
    let keep := fun row => predicate (partitionCells row)
    let actual := (file.trace predicate decision).scan projection keep
    let full := (readFile schema options limits (Discovery.entry bytes file.occurrence)).scan projection keep
    actual.rows = full.rows ∧ actual.termination = full.termination := by
  dsimp only
  rw [file.captured, readFile, file.opened]
  cases result : file.result with
  | error cause => simp [Captured.trace, result]
  | ok bound =>
    by_cases skip : (file.eof && (decision bound.partition.cells == some false &&
        predicate bound.partition.cells == some false)) = true
    · have flags := skip
      simp only [Bool.and_eq_true, beq_iff_eq] at flags
      have certified : certify limits maxCheckGroups (.ok bound) = true :=
        (congrArg (certify limits maxCheckGroups) result).symm.trans (file.verified.trans flags.1)
      have eof := certify_eof bound certified
      simp only [Captured.trace, result, skip, ite_true, Events.Trace.termination_scan]
      constructor
      · rw [Events.Trace.rows_scan, Events.Trace.rows_scan, extend, ParquetScan.rows_extendTrace]
        simp [Events.Trace.rows, Scan.Projection.scan, Scan.Projection.project,
          Scan.select, List.filter_map, Function.comp_def, flags.2.2]
      · simp [extend, ParquetScan.extendTrace, atFile, eof]
    · simp [Captured.trace, result, skip]

private theorem assemble_map {A B : Type} (trace : B → Trace schema) (f : A → B) (items : List A) :
    ParquetScan.assemble trace (items.map f) = ParquetScan.assemble (trace ∘ f) items := by
  induction items with
  | nil => rfl
  | cons item rest ih => simp only [List.map_cons, ParquetScan.assemble, Function.comp_apply, ih]

theorem run_collect_eq_scan (checked : Checked schema options admission limits maxCheckGroups bytes listing)
    (predicate decision : Scan.Predicate schema.partitions.toScan Cell)
    (projection : Scan.Projection schema.output) :
    Except.ok (checked.run predicate decision projection).collect =
      (Discovery.scan schema options admission limits bytes listing).map
        (fun trace => (trace.scan projection (fun row => predicate (partitionCells row))).collect) := by
  rw [Discovery.scan, checked.admitted]
  simp only [Except.map, Checked.run, ParquetScan.assembleTR_eq, assemble_map]
  apply congrArg Except.ok
  rw [ParquetScan.assemble_scan, ParquetScan.assemble_scan]
  let keep : Scan.Predicate schema.output Cell := fun row => predicate (partitionCells row)
  let actual (file : Captured schema options limits maxCheckGroups bytes) :=
    (file.trace predicate decision).scan projection keep
  let full (file : Captured schema options limits maxCheckGroups bytes) :=
    (readFile schema options limits (Discovery.entry bytes file.occurrence)).scan projection keep
  change (ParquetScan.assemble actual checked.files).collect =
    (ParquetScan.assemble full checked.files).collect
  have agrees := ParquetScan.assemble_observation_of_mem actual full checked.files
    (fun file _ => file_observation file predicate decision projection)
  simp only [Events.Trace.collect, agrees.1, agrees.2]

theorem prepare_run_collect_eq_scan (schema : Schema) (options : PartitionPath.Options)
    (admission : Inventory.Limits) (limits : Parquet.FlatProjection.Events.Limits) (maxCheckGroups : Nat)
    (bytes : String → Bytes) (listing : List String)
    (predicate decision : Scan.Predicate schema.partitions.toScan Cell)
    (projection : Scan.Projection schema.output) :
    (Prepared.prepare schema options admission limits maxCheckGroups bytes listing).map
      (fun checked => (checked.run predicate decision projection).collect) =
      (Discovery.scan schema options admission limits bytes listing).map
        (fun trace => (trace.scan projection (fun row => predicate (partitionCells row))).collect) := by
  cases captured : Prepared.prepare schema options admission limits maxCheckGroups bytes listing with
  | ok checked => exact run_collect_eq_scan checked predicate decision projection
  | error cause =>
    unfold Prepared.prepare at captured
    split at captured
    · rename_i reason found
      cases captured
      simp [Discovery.scan, found, Except.map]
    · contradiction

end Silmaril.Proofs.Formats.Hive.Manifest.Heterogeneous.Discovery.Prepared
