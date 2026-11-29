module

public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc.Defs
import Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc.Conversion

namespace Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc

open Silmaril.Relational

public section

theorem schemaOfFor_exact {K : Type} {source : Signature K} {schema : Schema K}
    (declared : declarations source = schema.fields.map (fun field => (fieldName field, field))) :
    schemaOfFor source = schema := by
  cases schema
  simp [schemaOfFor, declared, List.map_map, Function.comp_def]

theorem schemaOf_exact {source : Signature} {schema : Schema}
    (declared : declarations source = schema.fields.map (fun field => (fieldName field, field))) :
    schemaOf source = schema :=
  schemaOfFor_exact declared

theorem emit_read_error {Failure : Type} {limits : Batch.Limits} {source : Signature}
    {trace : Arrow.Events.Trace source Value Failure} {cause : Failure}
    (failed : trace.termination = .readError cause) :
    emit limits (.ok ⟨source, trace⟩) = .error (.readError cause (trace.batches.map eraseBatch)) := by
  exact Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc.read_error_iff.mpr ⟨failed, rfl⟩

theorem emit_readback {Failure : Type} {limits : Batch.Limits}
    {source : Signature} {trace : Arrow.Events.Trace source Value Failure} {wire : KBytes}
    (accepted : emit limits (.ok ⟨source, trace⟩) = .ok wire) :
    trace.termination = .eos ∧ Stream.Writer.Readback limits (schemaOf source) (trace.batches.map eraseBatch) wire :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc.emit_readback accepted

/-- The strict IPC reader observes the same positional names and fields,
complete batches and EOS when the input labels are the field names. -/
theorem agrees_events {Failure : Type} {limits : Batch.Limits}
    {source : Signature} {trace : Arrow.Events.Trace source Value Failure} {wire : KBytes}
    {native : Σ sig : Signature, Events.Trace sig}
    (names : declarations source = (schemaOf source).fields.map (fun field => (fieldName field, field)))
    (accepted : emit limits (.ok ⟨source, trace⟩) = .ok wire)
    (readback : Events.read limits wire = .ok native) :
    declarations native.1 = declarations source ∧
      native.2.batches.map eraseBatch = trace.batches.map eraseBatch ∧ native.2.termination = .eos :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc.agrees_events names accepted readback

theorem selected_names {K : Type} {source selected : Signature K}
    {fields : List (Field K)} (selection : Scan.Projection source)
    (names : declarations source = fields.map (fun field => (fieldName field, field)))
    (ordered : declarations selected = List.ofFn (fun i => source.kind (selection.index i))) :
    declarations selected = (schemaOfFor selected).fields.map (fun field => (fieldName field, field)) :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc.selected_names selection names ordered

theorem emitFor_read_error_iff {K : Type} [IpcKind K] [DecidableEq K] {Failure : Type}
    {limits : Batch.Limits} {source : Signature K}
    {trace : Arrow.Events.Trace source ValueFor Failure} {cause : Failure}
    {completed : List Batch.Rows.Observation} :
    emitFor limits (.ok ⟨source, trace⟩) = .error (.readError cause completed) ↔
      trace.termination = .readError cause ∧ trace.batches.map eraseBatch = completed :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc.read_error_iff

theorem emitFor_writer_error_iff {K : Type} [IpcKind K] [DecidableEq K] {Failure : Type}
    {limits : Batch.Limits} {source : Signature K}
    {trace : Arrow.Events.Trace source ValueFor Failure} {cause : Stream.Writer.Error} :
    emitFor limits (.ok ⟨source, trace⟩) = .error (.writer cause) ↔
      trace.termination = .eos ∧
      Stream.Writer.emitFor limits (schemaOfFor source) (trace.batches.map eraseBatch) = .error cause :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc.writer_error_iff

theorem emitFor_readback {K : Type} [IpcKind K] [DecidableEq K] {Failure : Type}
    {limits : Batch.Limits} {source : Signature K}
    {trace : Arrow.Events.Trace source ValueFor Failure} {wire : KBytes}
    (accepted : emitFor limits (.ok ⟨source, trace⟩) = .ok wire) :
    trace.termination = .eos ∧ Stream.Writer.Readback limits (schemaOfFor source)
      (trace.batches.map eraseBatch) wire :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc.emit_readback accepted

theorem agrees_eventsFor {K : Type} [IpcKind K] [DecidableEq K] {Failure : Type}
    {limits : Batch.Limits} {source : Signature K} {trace : Arrow.Events.Trace source ValueFor Failure}
    {wire : KBytes} {native : Σ sig : Signature K, Events.Trace sig}
    (names : declarations source = (schemaOfFor source).fields.map (fun field => (fieldName field, field)))
    (accepted : emitFor limits (.ok ⟨source, trace⟩) = .ok wire)
    (readback : Events.readFor K limits wire = .ok native) :
    declarations native.1 = declarations source ∧
      native.2.batches.map eraseBatch = trace.batches.map eraseBatch ∧ native.2.termination = .eos :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc.agrees_events names accepted readback

end

end Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc
