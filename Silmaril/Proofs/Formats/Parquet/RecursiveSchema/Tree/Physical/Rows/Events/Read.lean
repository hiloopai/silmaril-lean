module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Thms
import Silmaril.Formats.Parquet.Reader.Recursive.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Thms
import Silmaril.Semantics.Relational.Scan.Thms
import Silmaril.Semantics.Relational.Table.Thms
import Mathlib.Data.List.Forall2

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events

open Silmaril.Formats Parquet
open Parquet.RecursiveSchema.Tree.Physical
open Parquet.RecursiveSchema.Tree.Physical.Rows
open Parquet.RecursiveSchema.Tree.Physical.Rows.Events
open Silmaril.Relational
open Arrow.RecursiveSchema.Stream.Events (untypeRow untypeRow_typedRow untype_projectRow projectTrace projectCells)

private theorem erase_table (fields : List (Arrow.RecursiveSchema.Field LogicalKind))
    (batch : Observation) (fits : ∀ row ∈ batch.rows, RowFits fields row)
    (count : batch.rows.length = batch.rowCount) :
    eraseBatch (AlignedColumns.ofRows (table fields batch fits)) = batch := by
  have rows : (table fields batch fits).map untypeRow = batch.rows := by
    unfold table
    rw [List.map_map]
    calc
      _ = batch.rows.attach.map Subtype.val := by
        apply List.map_congr_left
        intro row _
        have checked := fits row.val row.property
        exact untypeRow_typedRow checked.length_eq.symm (fun left right => checked.get left right)
      _ = _ := List.attach_map_subtype_val _
  unfold eraseBatch
  rw [AlignedColumns.toRows_ofRows, rows]
  simp only [AlignedColumns.ofRows, table, List.length_map, List.length_attach, count]

private theorem erase_projectColumns {source : Signature} (selection : Scan.Projection source)
    (batch : Arrow.Events.Batch source ValueFor) :
    eraseBatch (selection.projectColumns batch) = projectObservation selection (eraseBatch batch) := by
  have rows : (selection.projectColumns batch).toRows = selection.project batch.toRows :=
    selection.rowsEquiv_projectColumns batch
  simp only [eraseBatch, projectObservation, Scan.Projection.rowCount_projectColumns,
    rows, Scan.Projection.project, List.map_map, Function.comp_def, untype_projectRow]

public theorem readSource_wire {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {limits : Limits} {compiled : Compiled schemaLimits snapshot} {events : Σ source : Signature, Trace source}
    (accepted : readSource limits compiled = .ok events) : SourceWire limits compiled events.1 events.2 := by
  have logical := Parquet.Reader.Recursive.GroupsFor.events_wire
    (groups := sourceOf limits compiled) (erase := fun {_} => eraseBatch)
    (fun batch valid => erase_table _ batch valid.2 valid.1) accepted
  have groups := logical.completed.groups
  simp only [sourceOf, List.length_map] at groups
  exact ⟨logical, List.Forall₂.imp (fun _ _ => readGroup_checked) groups⟩

public theorem failure {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {limits : Limits} {compiled : Compiled schemaLimits snapshot}
    {source : Signature} {events : Trace source} {ordinal : Nat} {cause : Rows.Error}
    (wire : SourceWire limits compiled source events)
    (failed : events.termination = .readError (.group ordinal cause)) :
    ordinal = events.batches.length ∧ readGroupChecked compiled limits ordinal = .error cause := by
  obtain ⟨group, original, found, reached, reported⟩ := wire.logical.completed.failure failed
  change Events.Error.group group original = Events.Error.group ordinal cause at reported
  cases reported
  simp only [sourceOf, List.length_map] at found
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp found
  rw [List.getElem?_range (by simpa using bound)] at found
  refine ⟨(Option.some.inj found).symm, ?_⟩
  change readGroup compiled limits ordinal = .error cause at reached
  unfold readGroup at reached
  cases decoded : readGroupChecked compiled limits ordinal with
  | ok result => simp [decoded, Except.map] at reached
  | error refusal =>
    simp [decoded, Except.map] at reached
    exact congrArg Except.error reached

public theorem read_wire {schemaLimits : Snapshot.Limits} {limits : Limits} {bytes : Bytes}
    {events : Σ source : Signature, Trace source} (accepted : read schemaLimits limits bytes = .ok events) :
    ∃ opened, RecursiveSchema.Tree.Physical.openFile schemaLimits bytes = .ok opened ∧ SourceWire limits opened.schema events.1 events.2 := by
  unfold RecursiveSchema.Tree.Physical.Rows.Events.read at accepted
  split at accepted
  · contradiction
  · rename_i opened original
    exact ⟨opened, original, readSource_wire accepted⟩

public theorem readProjected_wire {schemaLimits : Snapshot.Limits} {limits : Limits} {bytes : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {events : Σ source : Signature, Trace source}
    (accepted : readProjected schemaLimits limits bytes selection = .ok events) :
    ProjectedWire schemaLimits limits bytes selection events := by
  cases original : read schemaLimits limits bytes with
  | error cause =>
    simp [readProjected, Arrow.RecursiveSchema.Stream.Events.project, original, Except.map] at accepted
  | ok full =>
    obtain ⟨source, trace⟩ := full
    have equality : ⟨(selection source).schema, projectTrace (selection source) trace⟩ = events := by
      simpa [readProjected, Arrow.RecursiveSchema.Stream.Events.project, original, Except.map] using accepted
    obtain ⟨opened, admitted, wire⟩ := read_wire original
    subst events
    exact ⟨opened, source, trace, admitted, wire, rfl, rfl,
      by simp only [projectTrace, List.map_map, Function.comp_def, erase_projectColumns], rfl⟩

public theorem projected_groups {schemaLimits : Snapshot.Limits} {limits : Limits} {bytes : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {events : Σ source : Signature, Trace source}
    (wire : ProjectedWire schemaLimits limits bytes selection events) :
    ∃ source opened, RecursiveSchema.Tree.Physical.openFile schemaLimits bytes = .ok opened ∧
      List.Forall₂ (fun group batch => ∃ result,
        readGroupChecked opened.schema limits group = .ok result ∧
        batch = projectObservation (selection source) result.observation)
        ((List.range opened.snapshot.groupCount).take events.2.batches.length)
        (events.2.batches.map eraseBatch) := by
  obtain ⟨opened, source, trace, admitted, original, selected, _, batches, _⟩ := wire.original
  refine ⟨source, opened, admitted, ?_⟩
  rw [batches, List.forall₂_map_right_iff]
  have count : events.2.batches.length = trace.batches.length := by rw [selected]; simp [projectTrace]
  rw [count]
  exact original.groups.imp fun _ _ ⟨result, accepted, equal⟩ =>
    ⟨result, accepted, congrArg (projectObservation (selection source)) equal.symm⟩

public theorem projected_complete {schemaLimits : Snapshot.Limits} {limits : Limits} {bytes : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {events : Σ source : Signature, Trace source}
    (wire : ProjectedWire schemaLimits limits bytes selection events) (ending : events.2.termination = .eos) :
    ∃ opened, RecursiveSchema.Tree.Physical.openFile schemaLimits bytes = .ok opened ∧ events.2.batches.length = opened.snapshot.groupCount := by
  obtain ⟨opened, source, trace, admitted, original, selected, _, _, terminal⟩ := wire.original
  have count := original.logical.completed.eos_length (terminal.symm.trans ending)
  refine ⟨opened, admitted, ?_⟩
  subst events
  simpa [projectTrace, sourceOf] using count

public theorem projected_failure {schemaLimits : Snapshot.Limits} {limits : Limits} {bytes : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {events : Σ source : Signature, Trace source}
    {ordinal : Nat} {cause : Rows.Error} (wire : ProjectedWire schemaLimits limits bytes selection events)
    (failed : events.2.termination = .readError (.group ordinal cause)) :
    ordinal = events.2.batches.length ∧
      ∃ opened, RecursiveSchema.Tree.Physical.openFile schemaLimits bytes = .ok opened ∧
        readGroupChecked opened.schema limits ordinal = .error cause := by
  obtain ⟨opened, source, trace, original, checked, equality, _, _, termination⟩ := wire.original
  obtain ⟨reached, refusal⟩ := failure checked (termination.symm.trans failed)
  subst events
  exact ⟨by simpa [projectTrace] using reached, opened, original, refusal⟩

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events
