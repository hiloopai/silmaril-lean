module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.RoundTrip.Defs
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.RoundTrip.Bridges

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.RoundTrip

open Silmaril.Relational
open Arrow.RecursiveSchema (LogicalKind)
open Arrow.RecursiveSchema.Stream (Trace Completed RecordWire)
open Tree.Rows.Events (projectObservation)
open Writer.FromIpc (Selection SourceWire selected)

public section

/-- The first-leg IPC view determines the returned declaration, batches and exact EOS. -/
theorem ipc_projected {limits : Writer.FromIpc.Limits} {ipc : Arrow.RecursiveSchema.Batch.Limits}
    {input returned : KBytes} {checksum : Bool} {output : Writer.Output} {selection : Selection}
    (imported : Writer.FromIpc.convert limits input checksum selection = .ok output)
    (exported : Rows.Events.ToIpc.convert limits.parquet.schema.snapshot limits.parquet.reader
      ipc output.bytes = .ok returned) :
    IpcWire limits ipc input returned checksum selection :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.RoundTrip.ipc_projected imported exported

/-- Identity recovers the original ordered declaration and each complete batch. -/
theorem ipc_identity {limits : Writer.FromIpc.Limits} {ipc : Arrow.RecursiveSchema.Batch.Limits}
    {input returned : KBytes} {checksum : Bool} {output : Writer.Output}
    (imported : Writer.FromIpc.convert limits input checksum = .ok output)
    (exported : Rows.Events.ToIpc.convert limits.parquet.schema.snapshot limits.parquet.reader
      ipc output.bytes = .ok returned) :
    ∃ source, SourceWire limits.ipc input source ∧
      Arrow.RecursiveSchema.Stream.Writer.Readback ipc source.schema (source.batches.map Completed.observed) returned :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.RoundTrip.ipc_identity imported exported

/-- At each original batch ordinal both strict carriers have their own frame witness. -/
theorem ipc_batch_at {limits : Writer.FromIpc.Limits} {ipc : Arrow.RecursiveSchema.Batch.Limits}
    {input returned : KBytes} {checksum : Bool} {selection : Selection}
    (law : IpcWire limits ipc input returned checksum selection)
    {source : Trace LogicalKind} (opened : Arrow.RecursiveSchema.Stream.readFor LogicalKind limits.ipc input = .ok source)
    {index : Nat} {batch : Completed} (found : source.batches[index]? = some batch) :
    RecordWire limits.ipc source.schema input index batch.offset batch ∧
      ∃ (target : Trace LogicalKind) (targetBatch : Completed),
        SourceWire ipc returned target ∧ target.batches[index]? = some targetBatch ∧
        RecordWire ipc target.schema returned index targetBatch.offset targetBatch ∧
        targetBatch.observed = projectObservation (selected selection source) batch.observed :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.RoundTrip.ipc_batch_at law opened found

/-- The returned native events are the exact first-leg view of the checked original groups. -/
theorem parquet_projected {schemaLimits : Snapshot.Limits} {rows : Tree.Rows.Limits}
    {limits : Writer.FromIpc.Limits} {input : Bytes} {wire : KBytes} {checksum : Bool} {output : Writer.Output}
    {selection : Selection}
    (exported : Rows.Events.ToIpc.convert schemaLimits rows limits.ipc input selection = .ok wire)
    (imported : Writer.FromIpc.convert limits wire checksum = .ok output) :
    ParquetWire schemaLimits rows limits input wire selection output :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.RoundTrip.parquet_projected exported imported

/-- Identity retains the original declaration and complete ordered groups. -/
theorem parquet_identity {schemaLimits : Snapshot.Limits} {rows : Tree.Rows.Limits}
    {limits : Writer.FromIpc.Limits} {input : Bytes} {wire : KBytes} {checksum : Bool} {output : Writer.Output}
    (exported : Rows.Events.ToIpc.convert schemaLimits rows limits.ipc input = .ok wire)
    (imported : Writer.FromIpc.convert limits wire checksum = .ok output) :
    ParquetWire schemaLimits rows limits input wire Scan.Projection.id output :=
  parquet_projected exported imported

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.RoundTrip
