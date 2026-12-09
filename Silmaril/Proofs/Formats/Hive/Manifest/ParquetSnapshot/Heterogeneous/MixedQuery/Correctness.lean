module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.MixedQuery.Defs
import all Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.MixedQuery.Defs
import Silmaril.Formats.Hive.ParquetScan.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Int32.Pruning.Thms
import Silmaril.Formats.Arrow.Events.Thms

public section

namespace Silmaril.Proofs.Formats.Hive.Manifest.MixedQuery

open Silmaril.Formats Silmaril.Relational Silmaril.Formats.Hive
open _root_.Silmaril.Formats.Hive.Manifest.MixedQuery
open _root_.Silmaril.Formats.Parquet.FlatProjection.Events
open Arrow.Events (EventStream)
open TypedPartitions (Convert)

variable {Failure : Type} {profile : Profile} {partition : PartitionPredicate profile}
variable {lookup : String → Except Failure Bytes}

private theorem emptyEOF_exact {trace : Trace profile Failure} (certified : emptyEOF trace = true) :
    trace = ⟨[], .eos⟩ := by
  cases trace with
  | mk batches stop =>
    cases batches <;> cases stop <;> simp_all [emptyEOF]

private theorem fileTrace_agrees (profile : Profile) (partition : PartitionPredicate profile)
    (entry : Entry profile) {left right : Logical.Stream Unit}
    (same : EventStream.Equivalent left right) :
    (fileTrace (Failure := Failure) profile partition entry left).rows =
      (fileTrace (Failure := Failure) profile partition entry right).rows ∧
    (fileTrace (Failure := Failure) profile partition entry left).termination =
      (fileTrace (Failure := Failure) profile partition entry right).termination := by
  cases left with
  | error a =>
    cases right with
    | error b =>
      have equal : a = b := Except.error.inj same
      subst b
      exact ⟨rfl, rfl⟩
    | ok b => cases same
  | ok left =>
    cases right with
    | error a => cases same
    | ok right =>
      obtain ⟨s, left⟩ := left
      obtain ⟨t, right⟩ := right
      have equal := EventStream.equivalent_open_schema same
      cases equal
      obtain ⟨rows, ended⟩ := EventStream.equivalent_open_iff.mp same
      by_cases labels : List.ofFn s.kind = List.ofFn profile.physical.kind
      · have physical := schema_eq labels
        cases physical
        cases test : (partition entry.cells).getD false with
        | false => simp [fileTrace, attach, test, ended]
        | true =>
          constructor
          · have mapped := congrArg
              (List.map (fun (row : Scan.Row profile.physical (fun _ => Arrow.Value)) =>
                TypedPartitions.extendRow row entry.cells)) rows
            simp only [fileTrace, dite_eq_left rfl, attach, test, ite_eq_left True.intro, ParquetScan.rows_extendTrace]
            exact mapped
          · simp [fileTrace, attach, test, ParquetScan.extendTrace, ended]
      · simp [fileTrace, labels]

private theorem plan_agrees {entry : Entry profile} (plan : Plan profile partition lookup entry) :
    plan.trace.rows = (referenceFile profile partition lookup entry).rows ∧
    plan.trace.termination = (referenceFile profile partition lookup entry).termination := by
  cases plan with
  | skip admitted =>
    rw [emptyEOF_exact admitted]
    exact ⟨rfl, rfl⟩
  | prune bytes found artifact =>
    simp only [referenceFile, found, fullFile, Plan.trace]
    exact fileTrace_agrees profile partition entry
      (artifact.scan_equivalent (Cause := Unit) profile.query.comparison profile.query.value Scan.Projection.id)
  | full captured found =>
    rw [referenceFile, found]
    exact ⟨rfl, rfl⟩

private theorem assemble_map {A B : Type} (trace : B → Trace profile Failure) (f : A → B) (items : List A) :
    ParquetScan.assemble trace (items.map f) = ParquetScan.assemble (trace ∘ f) items := by
  induction items with
  | nil => rfl
  | cons item rest ih => simp only [List.map_cons, ParquetScan.assemble, Function.comp_apply, ih]

theorem run_equivalent (checked : Checked profile partition lookup) (projection : Scan.Projection profile.output) :
    EventStream.Equivalent
      (.ok ⟨projection.schema, checked.run projection⟩)
      (.ok ⟨projection.schema, reference profile partition lookup checked.files projection⟩) := by
  unfold Checked.run reference Checked.files
  rw [ParquetScan.assembleTR_eq, ParquetScan.assembleTR_eq, assemble_map]
  obtain ⟨rows, ended⟩ := ParquetScan.assemble_observation (fun item => item.2.trace)
    (referenceFile profile partition lookup ∘ Sigma.fst) checked.plans (fun item => plan_agrees item.2)
  exact EventStream.scan_rechunk projection (fun _ => some true) rows ended

theorem prepare_files {AdmissionFailure : Type} (decision : PartitionPredicate profile)
    (limits : Hive.Manifest.Inventory.Limits) (options : Hive.PartitionPath.Options)
    (convert : Convert (fun _ : Arrow.FieldType => Arrow.Value) AdmissionFailure) (listing : List String) :
    (prepare profile partition decision lookup limits options convert listing).map Checked.files =
      Hive.Manifest.prepareOrderedInventory profile.physical profile.partitions limits options convert listing := by
  unfold prepare
  cases admitted : Hive.Manifest.prepareOrderedInventory profile.physical profile.partitions limits options convert listing
  · rfl
  · simp [Except.map, Checked.files, List.map_map, Function.comp_def]

end Silmaril.Proofs.Formats.Hive.Manifest.MixedQuery
