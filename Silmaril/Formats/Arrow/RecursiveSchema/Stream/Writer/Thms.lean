module

public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Stream.Writer.Construction
import Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Stream.Writer.Readback

@[expose] public section

namespace Silmaril.Formats.Arrow.RecursiveSchema.Stream.Writer

/-- Assembly preserves the exact consecutive byte regions and lengths. -/
theorem writeRecordsWith_wire {V : Type}
    {write : Batch.Rows.Observation V → Except Batch.Writer.Error KBytes} {start : Nat}
    {batches : List (Batch.Rows.Observation V)} {frames : List KBytes}
    (written : writeRecordsWith write start batches = .ok frames) :
    List.Forall₂ (fun batch frame => write batch = .ok frame) batches frames :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Writer.records_wire_with written

theorem assemble_extent (schemaFrame : KBytes) (frames : List KBytes) :
    (assemble schemaFrame frames).len = schemaFrame.len + (frames.map KBytes.len).sum + 8 ∧
      (assemble schemaFrame frames).toList =
        schemaFrame.toList ++ frames.flatMap KBytes.toList ++ StreamWriter.eos.toList :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Writer.assemble_extent schemaFrame frames

theorem serialize_over_batch_limit {limits : Batch.Limits} {schema : Schema} {batches : List Observation}
    (over : batches.length > limits.schema.ipc.batches) :
    serialize limits schema batches = .error (.batchLimit batches.length limits.schema.ipc.batches) := by
  simp [serialize, serializeFor, over]

theorem serialize_batch_error {limits : Batch.Limits} {schema : Schema}
    {batches : List Observation} {ordinal : Nat} {cause : Batch.Writer.Error}
    (failed : serialize limits schema batches = .error (.batch ordinal cause)) :
    RecordFailure limits schema 0 batches ordinal cause :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Writer.serialize_batch_error failed

theorem emit_serialize_error {limits : Batch.Limits} {schema : Schema} {batches : List Observation}
    {cause : Error} (failed : serialize limits schema batches = .error cause) :
    emit limits schema batches = .error cause := by
  change serializeFor limits schema batches = .error cause at failed
  simp [emit, emitFor, failed, bind, Except.bind]

/-- An indexed emission failure identifies the first refused input batch
and witnesses a complete serialized frame for each earlier observation. -/
theorem emit_batch_error {limits : Batch.Limits} {schema : Schema} {batches : List Observation}
    {ordinal : Nat} {cause : Batch.Writer.Error}
    (failed : emit limits schema batches = .error (.batch ordinal cause)) :
    RecordFailure limits schema 0 batches ordinal cause :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Writer.emit_batch_error failed

theorem serialize_wire {limits : Batch.Limits} {schema : Schema} {batches : List Observation}
    {wire : KBytes} (written : serialize limits schema batches = .ok wire) :
    Construction limits schema batches wire :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Writer.serialize_wire written

theorem emit_construction {limits : Batch.Limits} {schema : Schema} {batches : List Observation}
    {wire : KBytes} (written : emit limits schema batches = .ok wire) :
    Construction limits schema batches wire :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Writer.emit_construction written

/-- Success certifies the original schema and ordered logical observations
through the exact modern EOS, with the independent reader cursor chain. -/
theorem emit_readback {limits : Batch.Limits} {schema : Schema} {batches : List Observation}
    {wire : KBytes} (written : emit limits schema batches = .ok wire) :
    Readback limits schema batches wire :=
  (Proofs.Formats.Arrow.RecursiveSchema.Stream.Writer.emit_serialized written).2

/-- In either recursive profile the constructor emits one complete frame per
input observation in order, followed by the modern EOS. -/
theorem emitFor_construction {K : Type} [IpcKind K] [DecidableEq K] {limits : Batch.Limits}
    {schema : Schema K} {batches : List Observation} {wire : KBytes}
    (written : emitFor limits schema batches = .ok wire) :
    Construction limits schema batches wire :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Writer.emit_construction written

/-- Successful mixed or signed emission recovers the exact typed observations,
including explicit batch counts, with the original-wire cursor chain. -/
theorem emitFor_readback {K : Type} [IpcKind K] [DecidableEq K] {limits : Batch.Limits}
    {schema : Schema K} {batches : List Observation} {wire : KBytes}
    (written : emitFor limits schema batches = .ok wire) :
    Readback limits schema batches wire :=
  (Proofs.Formats.Arrow.RecursiveSchema.Stream.Writer.emit_serialized written).2

theorem emitFor_batch_error {K : Type} [IpcKind K] [DecidableEq K] {limits : Batch.Limits}
    {schema : Schema K} {batches : List Observation} {ordinal : Nat} {cause : Batch.Writer.Error}
    (failed : emitFor limits schema batches = .error (.batch ordinal cause)) :
    RecordFailure limits schema 0 batches ordinal cause :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Writer.emit_batch_error failed

end Silmaril.Formats.Arrow.RecursiveSchema.Stream.Writer
