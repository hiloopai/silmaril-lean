module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Events.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Thms

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events

open Silmaril.Formats Parquet Parquet.RecursiveSchema
open Tree.Mixed Tree.Mixed.Rows Tree.Mixed.Rows.Events
open Silmaril.Relational
open Arrow.RecursiveSchema.Stream.Events (eraseBatch projectTrace)
open Tree.Rows.Events (projected_observations projectObservation)

public theorem readSource_wire {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {limits : Tree.Rows.Limits} {compiled : Tree.Mixed.Compiled schemaLimits snapshot}
    {events : Σ source : Signature, Trace source}
    (accepted : readSource limits compiled = .ok events) : SourceWire limits compiled events.1 events.2 := by
  have logical := Parquet.Reader.Recursive.Groups.events_wire accepted
  have groups := logical.completed.groups
  simp only [sourceOf, List.length_map] at groups
  exact ⟨logical, List.Forall₂.imp (fun _ _ => readGroup_checked) groups⟩

public theorem failure {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {limits : Tree.Rows.Limits} {compiled : Tree.Mixed.Compiled schemaLimits snapshot}
    {source : Signature} {events : Trace source} {ordinal : Nat} {cause : Tree.Mixed.Rows.Error}
    (wire : SourceWire limits compiled source events)
    (failed : events.termination = .readError (.group ordinal cause)) :
    ordinal = events.batches.length ∧ readGroupChecked compiled limits ordinal = .error cause := by
  obtain ⟨group, original, found, reached, reported⟩ := wire.logical.completed.failure failed
  change Tree.Mixed.Rows.Events.Error.group group original = Tree.Mixed.Rows.Events.Error.group ordinal cause at reported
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

public theorem read_wire {schemaLimits : Snapshot.Limits} {limits : Tree.Rows.Limits} {bytes : Bytes}
    {events : Σ source : Signature, Trace source}
    (accepted : read schemaLimits limits bytes = .ok events) :
    ∃ opened, Tree.Mixed.openFile schemaLimits bytes = .ok opened ∧ SourceWire limits opened.schema events.1 events.2 := by
  unfold Tree.Mixed.Rows.Events.read at accepted
  split at accepted
  · contradiction
  · rename_i opened original
    exact ⟨opened, original, readSource_wire accepted⟩

public theorem readProjected_wire {schemaLimits : Snapshot.Limits} {limits : Tree.Rows.Limits} {bytes : Bytes}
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
    exact ⟨opened, source, trace, admitted, wire, rfl, rfl, projected_observations _ _, rfl⟩

public theorem projected_groups {schemaLimits : Snapshot.Limits} {limits : Tree.Rows.Limits} {bytes : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {events : Σ source : Signature, Trace source}
    (wire : ProjectedWire schemaLimits limits bytes selection events) :
    ∃ source opened, Tree.Mixed.openFile schemaLimits bytes = .ok opened ∧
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

public theorem projected_failure {schemaLimits : Snapshot.Limits} {limits : Tree.Rows.Limits} {bytes : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {events : Σ source : Signature, Trace source}
    {ordinal : Nat} {cause : Tree.Mixed.Rows.Error} (wire : ProjectedWire schemaLimits limits bytes selection events)
    (failed : events.2.termination = .readError (.group ordinal cause)) :
    ordinal = events.2.batches.length ∧
      ∃ opened, Tree.Mixed.openFile schemaLimits bytes = .ok opened ∧
        readGroupChecked opened.schema limits ordinal = .error cause := by
  obtain ⟨opened, source, trace, original, checked, equality, _, _, termination⟩ := wire.original
  obtain ⟨reached, refusal⟩ := failure checked (termination.symm.trans failed)
  subst events
  exact ⟨by simpa [projectTrace] using reached, opened, original, refusal⟩

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events
