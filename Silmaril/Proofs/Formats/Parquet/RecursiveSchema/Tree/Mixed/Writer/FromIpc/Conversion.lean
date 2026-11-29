module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Import.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Events.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.Thms

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc

open Silmaril.Formats
open Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed
open Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc
open Parquet.RecursiveSchema.Tree.Rows.Events (projectObservation projected_observations)
open Arrow.RecursiveSchema (LogicalKind)
open Arrow.RecursiveSchema.Stream (Trace Completed TraceWire)
open Arrow.RecursiveSchema.Stream.Import (admitFor admitFor_wire admitFor_terminal_wire)
open Arrow.RecursiveSchema.Stream.Events (eraseBatches_ofTrace)
open Arrow.RecursiveSchema.Batch.Rows (Observation)

public theorem projected_batches {ipc : Arrow.RecursiveSchema.Batch.Limits} {input : KBytes}
    {source : Trace LogicalKind} (wire : TraceWire ipc input source) (selection : Selection) :
    projectedBatches source wire selection = source.batches.map
      (projectObservation (selected selection source) ∘ Completed.observed) := by
  unfold projectedBatches
  rw [projected_observations, eraseBatches_ofTrace, List.map_map]

public theorem convert_open_error {limits : Limits} {input : KBytes} {checksum : Bool} {selection : Selection}
    {cause : Arrow.RecursiveSchema.Error}
    (original : Arrow.RecursiveSchema.readFrameFor LogicalKind limits.ipc.schema input = .error cause) :
    convert limits input checksum selection = .error (.openError cause) := by
  have opened := Arrow.RecursiveSchema.Stream.readTraceFor_open_error original
  have admitted : Arrow.RecursiveSchema.Stream.Import.admitFor LogicalKind limits.ipc input =
      .error (.openError cause) := by simp [Arrow.RecursiveSchema.Stream.Import.admitFor,
        Arrow.RecursiveSchema.Stream.Import.admitTrace, opened]
  unfold convert
  split <;> simp_all

public theorem convert_terminal_error {limits : Limits} {input : KBytes} {checksum : Bool} {selection : Selection}
    {source : Trace LogicalKind} {ordinal offset : Nat} {cause : Arrow.RecursiveSchema.Stream.Cause}
    (original : Arrow.RecursiveSchema.Stream.readTraceFor LogicalKind limits.ipc input = .ok source)
    (failed : source.terminal = .failed ordinal offset cause) :
    convert limits input checksum selection = .error (.terminal source
      (source.batches.map (projectObservation (selected selection source) ∘ Completed.observed))) := by
  have refused : Arrow.RecursiveSchema.Stream.Import.admitFor LogicalKind limits.ipc input =
      .error (.terminal source) := by
    simp [Arrow.RecursiveSchema.Stream.Import.admitFor,
      Arrow.RecursiveSchema.Stream.Import.admitTrace, original, failed]
  unfold convert
  split <;> simp_all [projected_batches]

public theorem terminal_wire {limits : Limits} {input : KBytes} {checksum : Bool} {selection : Selection}
    {source : Trace LogicalKind} {completed : List Observation}
    (rejected : convert limits input checksum selection = .error (.terminal source completed)) :
    TerminalWire limits.ipc input selection source completed := by
  unfold convert at rejected
  split at rejected
  · simp at rejected
  · rename_i trace admitted
    obtain ⟨rfl, rfl⟩ := Error.terminal.inj (Except.error.inj rejected)
    have original := admitFor_terminal_wire admitted
    exact ⟨original, projected_batches original.wire selection⟩
  · rename_i trace admitted
    have wire := (admitFor_wire admitted).wire
    cases written : Writer.emit limits.parquet (writerInput trace wire selection checksum) <;>
      simp [written, Except.mapError] at rejected

private theorem writer_result {limits : Limits} {input : KBytes} {checksum : Bool} {selection : Selection}
    {result : Except Writer.Error Writer.Output}
    (converted : convert limits input checksum selection = result.mapError Error.writer) :
    ∃ (source : Trace LogicalKind) (original : SourceWire limits.ipc input source),
      Writer.emit limits.parquet (writerInput source original.wire selection checksum) = result := by
  unfold convert at converted
  split at converted
  · cases result <;> simp [Except.mapError] at converted
  · cases result <;> simp [Except.mapError] at converted
  · rename_i source admitted
    have original := admitFor_wire admitted
    refine ⟨source, original, ?_⟩
    cases written : Writer.emit limits.parquet (writerInput source original.wire selection checksum) <;>
      cases result <;> simp_all [Except.mapError]

public theorem writer_wire {limits : Limits} {input : KBytes} {checksum : Bool} {selection : Selection}
    {cause : Writer.Error} (rejected : convert limits input checksum selection = .error (.writer cause)) :
    ∃ (source : Trace LogicalKind) (original : SourceWire limits.ipc input source),
      Writer.emit limits.parquet (writerInput source original.wire selection checksum) = .error cause :=
  writer_result (result := .error cause) rejected

public theorem readback {limits : Limits} {input : KBytes} {checksum : Bool} {selection : Selection}
    {output : Writer.Output} (accepted : convert limits input checksum selection = .ok output) :
    Readback limits input checksum selection output := by
  obtain ⟨source, original, written⟩ := writer_result (result := .ok output) accepted
  obtain ⟨groups, construction, reopened⟩ := Writer.emit_wire written
  exact ⟨source, original, groups, written, construction, reopened⟩

public theorem batch_group {limits : Limits} {input : KBytes} {checksum : Bool} {selection : Selection}
    {source : Trace LogicalKind} {snapshot : Parquet.Snapshot.Checked}
    {compiled : Compiled limits.parquet.schema.snapshot snapshot} {groups : List Writer.WrittenGroup}
    (original : SourceWire limits.ipc input source)
    (reopened : Writer.GroupsReadback limits.parquet compiled 0
      (writerInput source original.wire selection checksum).groups groups)
    {index : Nat} {batch : Completed} (found : source.batches[index]? = some batch) :
    Arrow.RecursiveSchema.Stream.RecordWire limits.ipc source.schema input index batch.offset batch ∧
      ∃ group, groups[index]? = some group ∧ Writer.GroupReadback limits.parquet compiled index
        (projectObservation (selected selection source) batch.observed) group := by
  have observed : (writerInput source original.wire selection checksum).groups[index]? =
      some (projectObservation (selected selection source) batch.observed) := by
    simp [writerInput, projected_batches, List.getElem?_map, found, Function.comp_def]
  exact ⟨by simpa only [Nat.zero_add] using original.wire.chain.record_at found,
    by simpa only [Nat.zero_add] using Writer.GroupsReadback.group_at reopened observed⟩

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc
