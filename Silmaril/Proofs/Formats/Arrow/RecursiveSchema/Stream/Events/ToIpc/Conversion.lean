module

public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Writer.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Thms

namespace Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc

open Silmaril.Formats
open Silmaril.Formats.Arrow
open Silmaril.Relational
open RecursiveSchema (IpcKind Field)
open RecursiveSchema.Stream.Events (Signature ValueFor declarations eraseBatch fieldName)
open RecursiveSchema.Stream.Events.ToIpc

public theorem emit_readback {K : Type} [IpcKind K] [DecidableEq K] {Failure : Type} {limits : RecursiveSchema.Batch.Limits}
    {source : Signature K} {trace : Arrow.Events.Trace source ValueFor Failure} {wire : KBytes}
    (accepted : emitFor limits (.ok ⟨source, trace⟩) = .ok wire) :
    trace.termination = .eos ∧
      RecursiveSchema.Stream.Writer.Readback limits (schemaOfFor source) (trace.batches.map eraseBatch) wire := by
  cases ending : trace.termination with
  | closed => simp [emitFor, ending] at accepted
  | readError cause => simp [emitFor, ending] at accepted
  | closeError cause => simp [emitFor, ending] at accepted
  | eos =>
    cases written : RecursiveSchema.Stream.Writer.emitFor limits (schemaOfFor source) (trace.batches.map eraseBatch) with
    | error cause => simp [emitFor, ending, written, Except.mapError] at accepted
    | ok output =>
      have same : output = wire := by simpa [emitFor, ending, written, Except.mapError] using accepted
      exact ⟨rfl, same ▸ RecursiveSchema.Stream.Writer.emitFor_readback written⟩

public theorem agrees_events {K : Type} [IpcKind K] [DecidableEq K] {Failure : Type} {limits : RecursiveSchema.Batch.Limits}
    {source : Signature K} {trace : Arrow.Events.Trace source ValueFor Failure} {wire : KBytes}
    {native : Σ sig : Signature K, RecursiveSchema.Stream.Events.Trace sig}
    (names : declarations source = (schemaOfFor source).fields.map (fun field => (fieldName field, field)))
    (accepted : emitFor limits (.ok ⟨source, trace⟩) = .ok wire)
    (readback : RecursiveSchema.Stream.Events.readFor K limits wire = .ok native) :
    declarations native.1 = declarations source ∧
      native.2.batches.map eraseBatch = trace.batches.map eraseBatch ∧ native.2.termination = .eos := by
  obtain ⟨_, checked⟩ := emit_readback accepted
  obtain ⟨_, _, strict, _, schema, batches, ending, _, _⟩ := checked.result
  obtain ⟨declared, groups, terminal⟩ :=
    RecursiveSchema.Stream.Events.readFor_checked_eos strict ending readback
  rw [schema, ← names] at declared
  exact ⟨declared, groups.trans batches, terminal⟩

public theorem selected_names {K : Type} {source selected : Signature K}
    {fields : List (Field K)} (selection : Scan.Projection source)
    (names : declarations source = fields.map (fun field => (fieldName field, field)))
    (ordered : declarations selected = List.ofFn (fun i => source.kind (selection.index i))) :
    declarations selected = (schemaOfFor selected).fields.map (fun field => (fieldName field, field)) := by
  have name (i : Fin source.width) : (source.kind i).1 = fieldName (source.kind i).2 := by
    have member : source.kind i ∈ declarations source := List.mem_ofFn.mpr ⟨i, rfl⟩
    rw [names] at member
    obtain ⟨field, _, equality⟩ := List.mem_map.mp member
    simp [← equality]
  simp only [schemaOfFor, ordered, List.map_ofFn, Function.comp_def]
  exact congrArg List.ofFn (funext fun i => Prod.ext (name (selection.index i)) rfl)

public theorem read_error_iff {K : Type} [IpcKind K] [DecidableEq K] {Failure : Type}
    {limits : RecursiveSchema.Batch.Limits} {source : Signature K}
    {trace : Arrow.Events.Trace source ValueFor Failure} {cause : Failure}
    {completed : List RecursiveSchema.Batch.Rows.Observation} :
    emitFor limits (.ok ⟨source, trace⟩) = .error (.readError cause completed) ↔
      trace.termination = .readError cause ∧ trace.batches.map eraseBatch = completed := by
  cases ending : trace.termination with
  | eos =>
    cases writer : RecursiveSchema.Stream.Writer.emitFor limits (schemaOfFor source) (trace.batches.map eraseBatch) <;>
      simp [emitFor, ending, writer, Except.mapError]
  | closed | readError _ | closeError _ => simp [emitFor, ending]

public theorem writer_error_iff {K : Type} [IpcKind K] [DecidableEq K] {Failure : Type}
    {limits : RecursiveSchema.Batch.Limits} {source : Signature K}
    {trace : Arrow.Events.Trace source ValueFor Failure} {cause : RecursiveSchema.Stream.Writer.Error} :
    emitFor limits (.ok ⟨source, trace⟩) = .error (.writer cause) ↔
      trace.termination = .eos ∧
      RecursiveSchema.Stream.Writer.emitFor limits (schemaOfFor source)
        (trace.batches.map eraseBatch) = .error cause := by
  cases ending : trace.termination with
  | eos =>
    cases writer : RecursiveSchema.Stream.Writer.emitFor limits (schemaOfFor source) (trace.batches.map eraseBatch) <;>
      simp [emitFor, ending, writer, Except.mapError]
  | closed | readError _ | closeError _ => simp [emitFor, ending]

end Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc
