module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.ToIpc.Defs

/-! Observational laws for the checked mixed bridge compositions. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.RoundTrip

open Arrow.RecursiveSchema (LogicalKind)
open Arrow.RecursiveSchema.Stream.Events (declarations eraseBatch projectTrace)
open Arrow.RecursiveSchema.Stream.Events.ToIpc (schemaOfFor)
open Tree.Rows.Events (projectObservation)
open Writer.FromIpc (Selection SourceWire writerInput)

public section

/-- Both original strict IPC reads are witnessed. The returned declaration
and ordered complete batches are those supplied by the first-leg view. -/
structure IpcWire (limits : Writer.FromIpc.Limits) (ipc : Arrow.RecursiveSchema.Batch.Limits)
    (input returned : KBytes) (checksum : Bool) (selection : Selection) : Prop where
  original : ∃ (source : Arrow.RecursiveSchema.Stream.Trace LogicalKind)
      (wire : SourceWire limits.ipc input source) (plan : Repeated.Writer.Schema.Plan),
    let requested := writerInput source wire.wire selection checksum
    Repeated.Writer.Schema.planFor limits.parquet.schema true requested.schema = .ok plan ∧
    Arrow.RecursiveSchema.Stream.Writer.Readback ipc requested.schema requested.groups returned

/-- The original and returned native groups keep their own physical
witnesses. The observation compared at each ordinal is the same
positional Arrow projection, with its explicit row count. -/
structure ParquetWire (schemaLimits : Snapshot.Limits) (rows : Tree.Rows.Limits)
    (limits : Writer.FromIpc.Limits) (input : Bytes) (wire : KBytes)
    (selection : Selection) (output : Writer.Output) : Prop where
  original : ∃ (before : Source schemaLimits input) (source : Rows.Events.Signature)
      (trace : Rows.Events.Trace source) (after : Source limits.parquet.schema.snapshot output.bytes)
      (returned : Σ declaration : Rows.Events.Signature, Rows.Events.Trace declaration)
      (ipcTrace : Arrow.RecursiveSchema.Stream.Trace LogicalKind) (plan : Repeated.Writer.Schema.Plan),
    Mixed.openFile schemaLimits input = .ok before ∧
    Rows.Events.SourceWire rows before.schema source trace ∧ trace.termination = .eos ∧
    Mixed.openFile limits.parquet.schema.snapshot output.bytes = .ok after ∧
    Tree.Writer.declaration Rows.Events.leafKind after.schema = schemaOfFor (selection source).schema ∧
    Repeated.Writer.Schema.planFor limits.parquet.schema true (schemaOfFor (selection source).schema) = .ok plan ∧
    Rows.Events.read limits.parquet.schema.snapshot limits.parquet.reader output.bytes = .ok returned ∧
    declarations returned.1 = declarations (selection source).schema ∧
    returned.2.batches.map eraseBatch = (projectTrace (selection source) trace).batches.map eraseBatch ∧
    returned.2.termination = .eos ∧ after.snapshot.groupCount = before.snapshot.groupCount ∧
    SourceWire limits.ipc wire ipcTrace ∧
    ∀ ordinal < before.snapshot.groupCount, ∃ left record right,
      Rows.readGroupChecked before.schema rows ordinal = .ok left ∧
      ipcTrace.batches[ordinal]? = some record ∧
      Arrow.RecursiveSchema.Stream.RecordWire limits.ipc ipcTrace.schema wire ordinal record.offset record ∧
      Rows.readGroupChecked after.schema limits.parquet.reader ordinal = .ok right ∧
      record.observed = projectObservation (selection source) left.observation ∧
      right.observation = record.observed

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.RoundTrip
