module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Import.Thms
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.Conversion

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc

open Arrow.RecursiveSchema (LogicalKind)
open Arrow.RecursiveSchema.Stream (Trace Completed TraceWire RecordWire)
open Arrow.RecursiveSchema.Stream.Events (signature)
open Arrow.RecursiveSchema.Batch.Rows (Observation)
open Tree.Rows.Events (projectObservation)

public section

theorem writerInput_schema {ipc : Arrow.RecursiveSchema.Batch.Limits} {input : KBytes}
    {source : Trace LogicalKind} (wire : TraceWire ipc input source) (selection : Selection) (checksum : Bool) :
    (writerInput source wire selection checksum).schema.fields =
      List.ofFn (fun i => ((signature source.schema.fields).kind ((selected selection source).index i)).2) := by
  simp [writerInput, Arrow.RecursiveSchema.Stream.Events.ToIpc.schemaOfFor,
    Arrow.RecursiveSchema.Stream.Events.declarations, List.map_ofFn, Function.comp_def]
  rfl

theorem projected_batches {ipc : Arrow.RecursiveSchema.Batch.Limits} {input : KBytes}
    {source : Trace LogicalKind} (wire : TraceWire ipc input source) (selection : Selection) :
    projectedBatches source wire selection = source.batches.map
      (projectObservation (selected selection source) ∘ Completed.observed) :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.projected_batches wire selection

theorem writerInput_counts {ipc : Arrow.RecursiveSchema.Batch.Limits} {input : KBytes}
    {source : Trace LogicalKind} (wire : TraceWire ipc input source) (selection : Selection) (checksum : Bool) :
    (writerInput source wire selection checksum).groups.map Observation.rowCount =
      source.batches.map (fun batch => batch.observed.rowCount) := by
  rw [writerInput, projected_batches wire selection, List.map_map]
  rfl

theorem convert_open_error {limits : Limits} {input : KBytes} {checksum : Bool} {selection : Selection}
    {cause : Arrow.RecursiveSchema.Error}
    (original : Arrow.RecursiveSchema.readFrameFor LogicalKind limits.ipc.schema input = .error cause) :
    convert limits input checksum selection = .error (.openError cause) :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.convert_open_error original

/-- Original source failures take precedence over every target limit or schema refusal. -/
theorem convert_terminal_error {limits : Limits} {input : KBytes} {checksum : Bool} {selection : Selection}
    {source : Trace LogicalKind} {ordinal offset : Nat} {cause : Arrow.RecursiveSchema.Stream.Cause}
    (original : Arrow.RecursiveSchema.Stream.readTraceFor LogicalKind limits.ipc input = .ok source)
    (failed : source.terminal = .failed ordinal offset cause) :
    convert limits input checksum selection = .error (.terminal source
      (source.batches.map (projectObservation (selected selection source) ∘ Completed.observed))) :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.convert_terminal_error original failed

theorem convert_terminal_wire {limits : Limits} {input : KBytes} {checksum : Bool} {selection : Selection}
    {source : Trace LogicalKind} {completed : List Observation}
    (rejected : convert limits input checksum selection = .error (.terminal source completed)) :
    TerminalWire limits.ipc input selection source completed :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.terminal_wire rejected

/-- The target sees exactly the positional projection of a complete strict stream. -/
theorem convert_of_strict {limits : Limits} {input : KBytes} {checksum : Bool} {selection : Selection}
    {source : Trace LogicalKind} (original : SourceWire limits.ipc input source) :
    convert limits input checksum selection =
      (Writer.emit limits.parquet (writerInput source original.wire selection checksum)).mapError .writer := by
  have admitted := Arrow.RecursiveSchema.Stream.Import.admitFor_iff.mpr original.checked
  unfold convert
  split <;> simp_all

theorem convert_writer_wire {limits : Limits} {input : KBytes} {checksum : Bool} {selection : Selection}
    {cause : Writer.Error} (rejected : convert limits input checksum selection = .error (.writer cause)) :
    ∃ (source : Trace LogicalKind) (original : SourceWire limits.ipc input source),
      Writer.emit limits.parquet (writerInput source original.wire selection checksum) = .error cause :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.writer_wire rejected

theorem convert_readback {limits : Limits} {input : KBytes} {checksum : Bool} {selection : Selection}
    {output : Writer.Output} (accepted : convert limits input checksum selection = .ok output) :
    Readback limits input checksum selection output :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.readback accepted

/-- The original IPC frame and the corresponding original Parquet group
are linked by one exact positional projection of the typed observation. -/
theorem batch_group {limits : Limits} {input : KBytes} {checksum : Bool} {selection : Selection}
    {source : Trace LogicalKind} {snapshot : Snapshot.Checked}
    {compiled : Compiled limits.parquet.schema.snapshot snapshot} {groups : List Writer.WrittenGroup}
    (original : SourceWire limits.ipc input source)
    (reopened : Writer.GroupsReadback limits.parquet compiled 0
      (writerInput source original.wire selection checksum).groups groups)
    {index : Nat} {batch : Completed} (found : source.batches[index]? = some batch) :
    RecordWire limits.ipc source.schema input index batch.offset batch ∧
      ∃ group, groups[index]? = some group ∧ Writer.GroupReadback limits.parquet compiled index
        (projectObservation (selected selection source) batch.observed) group :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.batch_group original reopened found

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc
