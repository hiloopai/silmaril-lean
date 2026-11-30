module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Thms

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc

open Silmaril.Formats Silmaril.Relational
open Parquet Parquet.RecursiveSchema.Tree.Physical
open Parquet.RecursiveSchema.Tree.Physical.Rows.Events
open Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc
open Arrow.RecursiveSchema
open Arrow.RecursiveSchema.Stream.Events.ToIpc (schemaOfFor)

public theorem completed_groups {schemaLimits : Snapshot.Limits} {limits : Parquet.RecursiveSchema.Tree.Physical.Limits} {input : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {events : Σ source : Signature, Trace source}
    (completed : Completed schemaLimits limits input selection events) :
    ∃ source opened, Parquet.RecursiveSchema.Tree.Physical.openFile schemaLimits input = .ok opened ∧
      List.Forall₂ (fun group batch => ∃ result,
        Rows.readGroupChecked opened.schema limits group = .ok result ∧
        batch = ipcObservation (projectObservation (selection source) result.observation))
      (List.range opened.snapshot.groupCount) (events.2.batches.map (ipcObservation ∘ eraseBatch)) := by
  obtain ⟨source, opened, admitted, groups⟩ := completed.selected.groups
  obtain ⟨actual, original, count⟩ := completed.selected.complete completed.terminal
  have same := Except.ok.inj (original.symm.trans admitted)
  subst actual
  have full : (List.range opened.snapshot.groupCount).take events.2.batches.length =
      List.range opened.snapshot.groupCount := by simp [count]
  rw [full] at groups
  refine ⟨source, opened, admitted, ?_⟩
  rw [← List.map_map, List.forall₂_map_right_iff]
  exact groups.imp fun _ _ ⟨result, accepted, observed⟩ =>
    ⟨result, accepted, congrArg ipcObservation observed⟩

public theorem readback_groups {schemaLimits : Snapshot.Limits} {limits : Parquet.RecursiveSchema.Tree.Physical.Limits}
    {ipc : Binary.Stream.Limits} {input : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {wire : KBytes}
    (readback : Readback schemaLimits limits ipc input selection wire) :
    ∃ source opened checked, Parquet.RecursiveSchema.Tree.Physical.openFile schemaLimits input = .ok opened ∧
      Binary.Stream.read ipc wire = .ok checked ∧
      List.Forall₂ (fun group batch => ∃ result,
        Rows.readGroupChecked opened.schema limits group = .ok result ∧
        batch = ipcObservation (projectObservation (selection source) result.observation))
      (List.range opened.snapshot.groupCount) (checked.batches.map Arrow.RecursiveSchema.Stream.Completed.observed) := by
  obtain ⟨_, _, complete, encoded⟩ := readback.original
  obtain ⟨source, opened, admitted, groups⟩ := completed_groups complete
  obtain ⟨checked, _, read, _, _, batches, _, _, _⟩ := encoded.result
  exact ⟨source, opened, checked, admitted, read, batches.symm ▸ groups⟩

public theorem convert_readback {schemaLimits : Snapshot.Limits} {limits : Parquet.RecursiveSchema.Tree.Physical.Limits}
    {ipc : Binary.Stream.Limits} {input : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {wire : KBytes}
    (written : convert schemaLimits limits ipc input selection = .ok wire) :
    Readback schemaLimits limits ipc input selection wire := by
  cases projected : readProjected schemaLimits limits input selection with
  | error cause => simp [convert, projected] at written
  | ok events =>
    obtain ⟨source, trace⟩ := events
    cases ending : trace.termination <;> simp [convert, projected, ending] at written
    have emitted : Binary.Stream.Writer.emit ipc (schemaOfFor source)
        (trace.batches.map (ipcObservation ∘ eraseBatch)) = .ok wire := by
      cases result : Binary.Stream.Writer.emit ipc (schemaOfFor source)
        (trace.batches.map (ipcObservation ∘ eraseBatch)) <;>
        simp [result, Except.mapError] at written; simp_all
    exact ⟨⟨source, trace⟩, projected, ⟨readProjected_wire projected, ending⟩,
      (Binary.Stream.Writer.emit_wire emitted).2⟩

public theorem convert_group_failure {schemaLimits : Snapshot.Limits} {limits : Parquet.RecursiveSchema.Tree.Physical.Limits}
    {ipc : Binary.Stream.Limits} {input : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {ordinal : Nat} {cause : Rows.Error}
    {completedBatches : List Binary.Rows.Observation}
    (refused : convert schemaLimits limits ipc input selection = .error (.readError (.group ordinal cause) completedBatches)) :
    ∃ events, readProjected schemaLimits limits input selection = .ok events ∧
      ProjectedWire schemaLimits limits input selection events ∧
      events.2.termination = .readError (.group ordinal cause) ∧
      events.2.batches.map (ipcObservation ∘ eraseBatch) = completedBatches ∧ ordinal = completedBatches.length ∧
      ∃ opened, Parquet.RecursiveSchema.Tree.Physical.openFile schemaLimits input = .ok opened ∧
        Rows.readGroupChecked opened.schema limits ordinal = .error cause := by
  cases projected : readProjected schemaLimits limits input selection with
  | error original => simp [convert, projected] at refused
  | ok events =>
    obtain ⟨source, trace⟩ := events
    cases ending : trace.termination <;> simp [convert, projected, ending, Except.mapError] at refused
    case eos => split at refused <;> cases refused
    case readError original =>
      obtain ⟨rfl, exactPrefix⟩ := refused
      have wire := readProjected_wire projected
      obtain ⟨reached, native⟩ := projected_failure wire ending
      have count : trace.batches.length = completedBatches.length := by
        simpa only [List.length_map] using congrArg List.length exactPrefix
      exact ⟨⟨source, trace⟩, rfl, wire, ending, exactPrefix, reached.trans count, native⟩

public theorem convert_writer_error {schemaLimits : Snapshot.Limits} {limits : Parquet.RecursiveSchema.Tree.Physical.Limits}
    {ipc : Binary.Stream.Limits} {input : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {cause : Binary.Stream.Writer.Error}
    (refused : convert schemaLimits limits ipc input selection = .error (.writer cause)) :
    ∃ events, readProjected schemaLimits limits input selection = .ok events ∧
      Completed schemaLimits limits input selection events ∧
      Binary.Stream.Writer.emit ipc (schemaOfFor events.1)
        (events.2.batches.map (ipcObservation ∘ eraseBatch)) = .error cause := by
  cases projected : readProjected schemaLimits limits input selection with
  | error original => simp [convert, projected] at refused
  | ok events =>
    obtain ⟨source, trace⟩ := events
    cases ending : trace.termination <;> simp [convert, projected, ending] at refused
    have emitted : Binary.Stream.Writer.emit ipc (schemaOfFor source)
        (trace.batches.map (ipcObservation ∘ eraseBatch)) = .error cause := by
      cases result : Binary.Stream.Writer.emit ipc (schemaOfFor source)
        (trace.batches.map (ipcObservation ∘ eraseBatch)) <;>
        simp [result, Except.mapError] at refused; simp_all
    exact ⟨⟨source, trace⟩, rfl, ⟨readProjected_wire projected, ending⟩, emitted⟩

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc
