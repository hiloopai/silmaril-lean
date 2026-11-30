module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Thms
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc

open Silmaril.Relational
open Arrow.RecursiveSchema
open Arrow.RecursiveSchema.Stream.Events.ToIpc (schemaOfFor)

public section

/-- Visible binary leaves keep their ordered octets, including zero octets. -/
theorem ipcValue_byteArray (bytes : Bytes) :
    ipcValue (.leaf (.byteArray bytes)) = .binary bytes.toList := rfl

/-- Every row and every present container keeps its cells in original order.
Absent cells stay absent. -/
theorem ipcRow_map (row : Rows.Row) : ipcRow row = row.map (Option.map ipcValue) := by
  induction row with
  | nil => rfl
  | cons cell rest ih => cases cell <;> simp [ipcRow, ih]

theorem ipcValue_struct (fields : Rows.Row) :
    ipcValue (.struct fields) = .struct (fields.map (Option.map ipcValue)) :=
  congrArg Binary.Rows.Value.struct (ipcRow_map fields)

theorem ipcValue_list (elements : Rows.Row) :
    ipcValue (.list elements) = .list (elements.map (Option.map ipcValue)) :=
  congrArg Binary.Rows.Value.list (ipcRow_map elements)

/-- At source EOS each original group contributes its exact positional
observation to the writer, including its explicit row count. -/
theorem Completed.groups {schemaLimits : Snapshot.Limits} {limits : Physical.Limits} {input : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {events : Σ source : Signature, Trace source}
    (completed : Completed schemaLimits limits input selection events) :
    ∃ source opened, Physical.openFile schemaLimits input = .ok opened ∧
      List.Forall₂ (fun group batch => ∃ result,
        Rows.readGroupChecked opened.schema limits group = .ok result ∧
        batch = ipcObservation (projectObservation (selection source) result.observation))
      (List.range opened.snapshot.groupCount) (events.2.batches.map (ipcObservation ∘ eraseBatch)) :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.completed_groups completed

theorem convert_open_error {schemaLimits : Snapshot.Limits} {limits : Physical.Limits}
    {ipc : Binary.Stream.Limits} {input : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {cause : Repeated.Error}
    (failed : Physical.openFile schemaLimits input = .error cause) :
    convert schemaLimits limits ipc input selection = .error (.openError (.openError cause)) := by
  simp [convert, readProjected_open_error failed selection]

/-- A reached original error takes precedence over every target budget. -/
theorem convert_source_error {schemaLimits : Snapshot.Limits} {limits : Physical.Limits}
    {ipc : Binary.Stream.Limits} {input : Bytes}
    {selection : (source : Signature) → Scan.Projection source}
    {source : Signature} {trace : Trace source} {cause : Events.Error}
    (projected : readProjected schemaLimits limits input selection = .ok ⟨source, trace⟩)
    (failed : trace.termination = .readError cause) :
    convert schemaLimits limits ipc input selection =
      .error (.readError cause (trace.batches.map (ipcObservation ∘ eraseBatch))) := by
  simp [convert, projected, failed]

/-- Strict same-profile readback recovers the selected ordered declaration
and every original completed batch through exact EOS. -/
theorem convert_readback {schemaLimits : Snapshot.Limits} {limits : Physical.Limits}
    {ipc : Binary.Stream.Limits} {input : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {wire : KBytes}
    (written : convert schemaLimits limits ipc input selection = .ok wire) :
    Readback schemaLimits limits ipc input selection wire :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.convert_readback written

/-- The actual decoded IPC batches correspond to the original native groups
in order, after the same positional selection. -/
theorem Readback.groups {schemaLimits : Snapshot.Limits} {limits : Physical.Limits}
    {ipc : Binary.Stream.Limits} {input : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {wire : KBytes}
    (readback : Readback schemaLimits limits ipc input selection wire) :
    ∃ source opened checked, Physical.openFile schemaLimits input = .ok opened ∧
      Binary.Stream.read ipc wire = .ok checked ∧
      List.Forall₂ (fun group batch => ∃ result,
        Rows.readGroupChecked opened.schema limits group = .ok result ∧
        batch = ipcObservation (projectObservation (selection source) result.observation))
      (List.range opened.snapshot.groupCount) (checked.batches.map Stream.Completed.observed) :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.readback_groups readback

theorem convert_exact_eos {schemaLimits : Snapshot.Limits} {limits : Physical.Limits}
    {ipc : Binary.Stream.Limits} {input : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {wire : KBytes}
    (written : convert schemaLimits limits ipc input selection = .ok wire) :
    ∃ offset, Arrow.EnvelopeWire ipc.schema.ipc wire.toList offset .eos ∧ offset + 8 = wire.len := by
  obtain ⟨_, _, _, certificate⟩ := (convert_readback written).original
  obtain ⟨_, offset, _, _, _, _, _, eos, extent⟩ := certificate.result
  exact ⟨offset, eos, extent⟩

/-- The typed refusal identifies the original group and the exact projected prefix. -/
theorem convert_group_failure {schemaLimits : Snapshot.Limits} {limits : Physical.Limits}
    {ipc : Binary.Stream.Limits} {input : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {ordinal : Nat} {cause : Rows.Error}
    {completedBatches : List Binary.Rows.Observation}
    (refused : convert schemaLimits limits ipc input selection = .error (.readError (.group ordinal cause) completedBatches)) :
    ∃ events, readProjected schemaLimits limits input selection = .ok events ∧
      ProjectedWire schemaLimits limits input selection events ∧
      events.2.termination = .readError (.group ordinal cause) ∧
      events.2.batches.map (ipcObservation ∘ eraseBatch) = completedBatches ∧ ordinal = completedBatches.length ∧
      ∃ opened, Physical.openFile schemaLimits input = .ok opened ∧
        Rows.readGroupChecked opened.schema limits ordinal = .error cause :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.convert_group_failure refused

theorem convert_writer_error {schemaLimits : Snapshot.Limits} {limits : Physical.Limits}
    {ipc : Binary.Stream.Limits} {input : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {cause : Binary.Stream.Writer.Error}
    (refused : convert schemaLimits limits ipc input selection = .error (.writer cause)) :
    ∃ events, readProjected schemaLimits limits input selection = .ok events ∧
      Completed schemaLimits limits input selection events ∧
      Binary.Stream.Writer.emit ipc (schemaOfFor events.1)
        (events.2.batches.map (ipcObservation ∘ eraseBatch)) = .error cause :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.convert_writer_error refused

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc
