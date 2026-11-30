module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.ToIpc.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc.Thms

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.ToIpc

open Silmaril.Formats
open Silmaril.Relational
open Parquet Parquet.RecursiveSchema Parquet.RecursiveSchema.Tree.Mixed
open Parquet.RecursiveSchema.Tree.Mixed.Rows.Events (Signature Trace ProjectedWire readProjected readProjected_wire)
open Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.ToIpc
open Arrow.RecursiveSchema (LogicalKind)
open Arrow.RecursiveSchema.Stream.Events (declarations eraseBatch fieldName)
open Arrow.RecursiveSchema.Stream.Events.ToIpc
  (emitFor emitFor_read_error_iff emitFor_writer_error_iff schemaOfFor)

private theorem completed {schemaLimits : Snapshot.Limits} {limits : Tree.Rows.Limits} {input : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {events : Σ source : Signature, Trace source}
    (accepted : readProjected schemaLimits limits input selection = .ok events)
    (ending : events.2.termination = .eos) : Completed schemaLimits limits input selection events := by
  have wire := readProjected_wire accepted
  refine ⟨wire, ending, ?_⟩
  obtain ⟨source, opened, admitted, groups⟩ := wire.groups
  obtain ⟨actual, _, trace, openedExact, original, _, _, batches, terminal⟩ := wire.original
  have same : actual = opened := Except.ok.inj (openedExact.symm.trans admitted)
  subst actual
  have checkedCount := original.logical.completed.eos_length (terminal.symm.trans ending)
  change (trace.batches.map eraseBatch).length = (List.range opened.snapshot.groupCount).length at checkedCount
  have selectedCount : events.2.batches.length = trace.batches.length := by
    simpa only [List.length_map] using congrArg List.length batches
  rw [selectedCount, ← List.length_map (f := eraseBatch), checkedCount, List.take_length] at groups
  exact ⟨source, opened, admitted, groups⟩

private theorem selected_names {schemaLimits : Snapshot.Limits} {limits : Tree.Rows.Limits} {input : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {events : Σ source : Signature, Trace source}
    (wire : ProjectedWire schemaLimits limits input selection events) :
    declarations events.1 = (schemaOfFor events.1).fields.map (fun field => (fieldName field, field)) := by
  obtain ⟨_, source, _, _, original, _, declared, _, _⟩ := wire.original
  exact Arrow.RecursiveSchema.Stream.Events.ToIpc.selected_names (selection source)
    original.logical.fieldsExact declared

public theorem convert_readback {schemaLimits : Snapshot.Limits} {limits : Tree.Rows.Limits}
    {ipc : Arrow.RecursiveSchema.Batch.Limits} {input : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {wire : KBytes}
    (written : convert schemaLimits limits ipc input selection = .ok wire) :
    Readback schemaLimits limits ipc input selection wire := by
  cases projected : readProjected schemaLimits limits input selection with
  | error cause => simp [convert, projected, emitFor] at written
  | ok events =>
    obtain ⟨source, trace⟩ := events
    obtain ⟨ending, certificate⟩ := Arrow.RecursiveSchema.Stream.Events.ToIpc.emitFor_readback
      (by simpa [convert, projected] using written)
    exact ⟨⟨source, trace⟩, projected, completed projected ending, certificate⟩

public theorem agrees_events {schemaLimits : Snapshot.Limits} {limits : Tree.Rows.Limits}
    {ipc : Arrow.RecursiveSchema.Batch.Limits} {input : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {wire : KBytes}
    {selected : Σ source : Signature, Trace source}
    {native : Σ source : Signature, Arrow.RecursiveSchema.Stream.Events.Trace source}
    (projected : readProjected schemaLimits limits input selection = .ok selected)
    (written : convert schemaLimits limits ipc input selection = .ok wire)
    (readback : Arrow.RecursiveSchema.Stream.Events.readFor LogicalKind ipc wire = .ok native) :
    declarations native.1 = declarations selected.1 ∧
      native.2.batches.map eraseBatch = selected.2.batches.map eraseBatch ∧ native.2.termination = .eos := by
  obtain ⟨source, trace⟩ := selected
  exact Arrow.RecursiveSchema.Stream.Events.ToIpc.agrees_eventsFor (selected_names (readProjected_wire projected))
    (by simpa [convert, projected] using written) readback

public theorem convert_group_failure {schemaLimits : Snapshot.Limits} {limits : Tree.Rows.Limits}
    {ipc : Arrow.RecursiveSchema.Batch.Limits} {input : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {ordinal : Nat} {cause : Rows.Error}
    {completedBatches : List Arrow.RecursiveSchema.Batch.Rows.Observation}
    (refused : convert schemaLimits limits ipc input selection = .error (.readError (.group ordinal cause) completedBatches)) :
    ∃ events, readProjected schemaLimits limits input selection = .ok events ∧
      ProjectedWire schemaLimits limits input selection events ∧
      events.2.termination = .readError (.group ordinal cause) ∧ events.2.batches.map eraseBatch = completedBatches ∧
      ordinal = completedBatches.length ∧
      ∃ opened, Parquet.RecursiveSchema.Tree.Mixed.openFile schemaLimits input = .ok opened ∧
        Rows.readGroupChecked opened.schema limits ordinal = .error cause := by
  cases projected : readProjected schemaLimits limits input selection with
  | error original => simp [convert, projected, emitFor] at refused
  | ok events =>
    obtain ⟨source, trace⟩ := events
    obtain ⟨failed, exactPrefix⟩ := emitFor_read_error_iff.mp (by simpa [convert, projected] using refused)
    have wire := readProjected_wire projected
    obtain ⟨reached, native⟩ := Rows.Events.projected_failure wire failed
    have count : trace.batches.length = completedBatches.length := by
      simpa only [List.length_map] using congrArg List.length exactPrefix
    exact ⟨⟨source, trace⟩, rfl, wire, failed, exactPrefix, reached.trans count, native⟩

public theorem convert_writer_error {schemaLimits : Snapshot.Limits} {limits : Tree.Rows.Limits}
    {ipc : Arrow.RecursiveSchema.Batch.Limits} {input : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {cause : Arrow.RecursiveSchema.Stream.Writer.Error}
    (refused : convert schemaLimits limits ipc input selection = .error (.writer cause)) :
    ∃ events, readProjected schemaLimits limits input selection = .ok events ∧
      Completed schemaLimits limits input selection events ∧
      Arrow.RecursiveSchema.Stream.Writer.emitFor ipc (schemaOfFor events.1)
        (events.2.batches.map eraseBatch) = .error cause := by
  cases projected : readProjected schemaLimits limits input selection with
  | error original => simp [convert, projected, emitFor] at refused
  | ok events =>
    obtain ⟨source, trace⟩ := events
    obtain ⟨ending, original⟩ := emitFor_writer_error_iff.mp (by simpa [convert, projected] using refused)
    exact ⟨⟨source, trace⟩, rfl, completed projected ending, original⟩

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.ToIpc
