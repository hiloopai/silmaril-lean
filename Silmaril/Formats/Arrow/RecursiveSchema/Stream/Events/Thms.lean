module

public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Defs
import Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.Agreement
import Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.Projection

@[expose] public section

namespace Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events

open Silmaril.Relational

/-- Both the optional name and the exact recursive declaration round trip
in their original positions. -/
theorem declarations_signature {K : Type} (fields : List (Field K)) :
    declarations (signature fields) = fields.map (fun field => (fieldName field, field)) :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.declarations_signature fields

theorem untypeRow_typedRow {K V : Type} {fits : Field K → Option V → Prop}
    {fields : List (Field K)} {row : List (Option V)} (length : row.length = fields.length)
    (atCell : ∀ {i : Nat} (left : i < fields.length) (right : i < row.length), fits fields[i] row[i]) :
    untypeRow (typedRow fields row length atCell) = row :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.untypeRow_typedRow length atCell

theorem eraseBatchWith_ofBatchWith {K V : Type} {fits : Field K → Option V → Prop}
    (fields : List (Field K)) (batch : Batch.Rows.Observation V)
    (typed : ∀ row ∈ batch.rows, List.Forall₂ fits fields row)
    (count : batch.rows.length = batch.rowCount) :
    eraseBatchWith (ofBatchWith fields batch typed) = batch :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.eraseBatchWith_ofBatchWith fields batch typed count

theorem eraseBatchWith_projectColumns {K V : Type} {source : Signature K}
    {fits : Field K → Option V → Prop} (selection : Scan.Projection source)
    (batch : Arrow.Events.Batch source (TypedValue fits)) :
    eraseBatchWith (selection.projectColumns batch) = projectObservation selection (eraseBatchWith batch) :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.eraseBatchWith_projectColumns selection batch

theorem eraseRow_ofRow {K : Type} [FieldKind K] {fields : List (Field K)} {row : Batch.Rows.Row}
    (fits : Batch.Rows.RowFits fields row) : eraseRow (ofRow fields row fits) = row :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.eraseRow_ofRow fits

theorem eraseBatch_ofBatch {K : Type} [FieldKind K] (fields : List (Field K)) (batch : Batch.Rows.Observation)
    (fits : ∀ row ∈ batch.rows, Batch.Rows.RowFits fields row)
    (count : batch.rows.length = batch.rowCount) :
    eraseBatch (ofBatch fields batch fits) = batch :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.eraseBatch_ofBatch fields batch fits count

/-- The original complete batches round trip separately, including empty
batches and positive row counts at width zero. -/
theorem eraseBatches_ofTrace {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes} (trace : Stream.Trace K)
    (wire : Stream.TraceWire limits input trace) :
    (ofTrace trace wire).batches.map eraseBatch = trace.batches.map Stream.Completed.observed :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.eraseBatches_ofTrace trace wire

theorem readFor_open_error {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes}
    {cause : RecursiveSchema.Error} (original : Stream.readTraceFor K limits input = .error cause) :
    readFor K limits input = .error (.schema cause) := by
  unfold readFor
  split <;> simp_all

theorem read_open_error {limits : Batch.Limits} {input : KBytes} {cause : RecursiveSchema.Error}
    (original : Stream.readTrace limits input = .error cause) :
    read limits input = .error (.schema cause) :=
  readFor_open_error original

/-- Events preserve the schema, complete positional batches and terminal
outcome of the original checked stream witness. -/
theorem readFor_wire {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes} {events : Σ source : Signature K, Trace source}
    (accepted : readFor K limits input = .ok events) : StreamWire limits input events.1 events.2 :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.readFor_wire accepted

theorem read_wire {limits : Batch.Limits} {input : KBytes} {events : Σ source : Signature, Trace source}
    (accepted : read limits input = .ok events) : StreamWire limits input events.1 events.2 :=
  readFor_wire accepted

theorem readFor_failure {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes}
    {events : Σ source : Signature K, Trace source} {ordinal offset : Nat} {cause : Stream.Cause}
    (accepted : readFor K limits input = .ok events)
    (failed : events.2.termination = .readError (.failed ordinal offset cause)) :
    ordinal = events.2.batches.length ∧
      ∃ original unspent, Stream.readTraceFor K limits input = .ok original ∧
        original.terminal = .failed ordinal offset cause ∧
        Stream.FailureWire limits original.schema input offset unspent cause :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.readFor_failure accepted failed

theorem read_failure {limits : Batch.Limits} {input : KBytes}
    {events : Σ source : Signature, Trace source} {ordinal offset : Nat} {cause : Stream.Cause}
    (accepted : read limits input = .ok events)
    (failed : events.2.termination = .readError (.failed ordinal offset cause)) :
    ordinal = events.2.batches.length ∧
      ∃ original unspent, Stream.readTrace limits input = .ok original ∧
        original.terminal = .failed ordinal offset cause ∧
        Stream.FailureWire limits original.schema input offset unspent cause :=
  readFor_failure accepted failed

theorem readFor_eos {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes} {events : Σ source : Signature K, Trace source}
    (accepted : readFor K limits input = .ok events) (eos : events.2.termination = .eos) :
    ∃ offset, EnvelopeWire limits.schema.ipc input.toList offset .eos ∧ offset + 8 = input.len :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.readFor_eos accepted eos

theorem read_eos {limits : Batch.Limits} {input : KBytes} {events : Σ source : Signature, Trace source}
    (accepted : read limits input = .ok events) (eos : events.2.termination = .eos) :
    ∃ offset, EnvelopeWire limits.schema.ipc input.toList offset .eos ∧ offset + 8 = input.len :=
  readFor_eos accepted eos

/-- Shared Events of a successful strict stream have its original ordered
declarations, complete observations and EOS. -/
theorem readFor_checked_eos {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes}
    {original : Stream.Trace K} {ordinal offset : Nat} {events : Σ source : Signature K, Trace source}
    (checked : Stream.readFor K limits input = .ok original)
    (ending : original.terminal = .eos ordinal offset)
    (accepted : readFor K limits input = .ok events) :
    declarations events.1 = original.schema.fields.map (fun field => (fieldName field, field)) ∧
      events.2.batches.map eraseBatch = original.batches.map Stream.Completed.observed ∧
      events.2.termination = .eos :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.readFor_checked_eos checked ending accepted

theorem read_checked_eos {limits : Batch.Limits} {input : KBytes}
    {original : Stream.Trace} {ordinal offset : Nat} {events : Σ source : Signature, Trace source}
    (checked : Stream.read limits input = .ok original)
    (ending : original.terminal = .eos ordinal offset)
    (accepted : read limits input = .ok events) :
    declarations events.1 = original.schema.fields.map (fun field => (fieldName field, field)) ∧
      events.2.batches.map eraseBatch = original.batches.map Stream.Completed.observed ∧
      events.2.termination = .eos :=
  readFor_checked_eos checked ending accepted

/-- A projected read keeps the shared checked source trace and applies the
same positional Arrow projection to its declarations and batches. -/
theorem readProjectedFor_wire {K : Type} [IpcKind K] {limits : Batch.Limits}
    {input : KBytes} {selection : (source : Signature K) → Scan.Projection source}
    {events : Σ source : Signature K, Trace source}
    (accepted : readProjectedFor K limits input selection = .ok events) :
    ∃ (source : Signature K) (trace : Trace source),
      readFor K limits input = .ok ⟨source, trace⟩ ∧ StreamWire limits input source trace ∧
      events = ⟨(selection source).schema, projectTrace (selection source) trace⟩ :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.readProjectedFor_wire accepted

theorem untype_projectRow {K V : Type} {fits : Field K → Option V → Prop}
    {source : Signature K} (selection : Scan.Projection source) (row : Scan.Row source (TypedValue fits)) :
    untypeRow (selection.projectRow row) = projectCells selection (untypeRow row) :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.untype_projectRow selection row

/-- Projection preserves every batch count at any output width. -/
theorem projectTrace_counts {K : Type} [FieldKind K] {source : Signature K} {Failure : Type}
    (projection : Scan.Projection source)
    (trace : Formats.Arrow.Events.Trace source ValueFor Failure) :
    (projectTrace projection trace).batches.map (·.rowCount) = trace.batches.map (·.rowCount) :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.projectTrace_counts projection trace

theorem projectTrace_termination {K : Type} [FieldKind K] {source : Signature K} {Failure : Type}
    (projection : Scan.Projection source)
    (trace : Formats.Arrow.Events.Trace source ValueFor Failure) : (projectTrace projection trace).termination = trace.termination := rfl

theorem projectTrace_rows {K : Type} [FieldKind K] {source : Signature K} {Failure : Type}
    (projection : Scan.Projection source)
    (trace : Formats.Arrow.Events.Trace source ValueFor Failure) : (projectTrace projection trace).rows = projection.project trace.rows :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.projectTrace_rows projection trace

theorem projectTrace_id {K : Type} {V : Field K → Type} {source : Signature K} {Failure : Type}
    (trace : Formats.Arrow.Events.Trace source V Failure) :
    projectTrace (Scan.Projection.id source) trace = trace :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.projectTrace_id trace

theorem project_id {K Failure : Type} {V : Field K → Type}
    (stream : Arrow.Events.EventStream (Option String) V Failure) :
    project stream Scan.Projection.id = stream := by
  cases stream with
  | error cause => rfl
  | ok result =>
    obtain ⟨source, trace⟩ := result
    simp only [project, Except.map, projectTrace_id]
    rfl

theorem projectTrace_comp {K : Type} [FieldKind K] {source : Signature K} {Failure : Type}
    (first : Scan.Projection source)
    (second : Scan.Projection first.schema) (trace : Formats.Arrow.Events.Trace source ValueFor Failure) :
    projectTrace (first.comp second) trace = projectTrace second (projectTrace first trace) :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.projectTrace_comp first second trace

end Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events
