module

public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Writer.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Writer.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Thms
import Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Stream.Writer.Construction

@[expose] public section

namespace Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Stream.Writer

open Silmaril.Formats.Arrow.RecursiveSchema (Schema IpcKind)
open Silmaril.Formats.Arrow.RecursiveSchema.Batch (Limits)
open Silmaril.Formats.Arrow.RecursiveSchema.Stream (Completed Trace readFor readFor_iff readFor_eos readTraceFor_wire)
open Silmaril.Formats.Arrow.RecursiveSchema.Stream.Writer

private theorem records_exact {depth : Nat} {batches observations : List Observation}
    (same : batches.isEqv observations (Formats.Arrow.RecursiveSchema.Batch.Writer.agrees depth) = true) :
    observations = batches := by
  induction batches generalizing observations with
  | nil => cases observations <;> simp_all
  | cons batch batches ih =>
    cases observations with
    | nil => simp at same
    | cons observed rest =>
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp same
      exact congrArg₂ List.cons (Formats.Arrow.RecursiveSchema.Batch.Writer.agrees_exact head).symm (ih tail)

private theorem agrees_exact {K : Type} [DecidableEq K] {depth : Nat} {schema : Schema K} {batches : List Observation}
    {trace : Trace K} (same : agreesFor depth schema batches trace = true) :
    trace.schema = schema ∧ trace.batches.map Completed.observed = batches := by
  obtain ⟨header, records⟩ := Bool.and_eq_true_iff.mp same
  exact ⟨(Formats.Arrow.RecursiveSchema.Writer.equalSchemaFor_exact header).symm, records_exact records⟩

theorem emit_serialized {K : Type} [IpcKind K] [DecidableEq K] {limits : Limits} {schema : Schema K} {batches : List Observation}
    {wire : KBytes} (written : emitFor limits schema batches = .ok wire) :
    serializeFor limits schema batches = .ok wire ∧ Readback limits schema batches wire := by
  cases serialized : serializeFor limits schema batches with
  | error cause => simp [emitFor, serialized, bind, Except.bind] at written
  | ok bytes =>
    cases checked : readFor K limits bytes with
    | error cause => simp [emitFor, serialized, checked, Except.mapError, bind, Except.bind] at written
    | ok trace =>
      simp only [emitFor, serialized, checked, Except.mapError, bind, Except.bind] at written
      split at written
      · rename_i accepted
        cases Except.ok.inj written
        obtain ⟨originalSchema, observations⟩ := agrees_exact accepted
        obtain ⟨opened, _⟩ := readFor_iff.mp checked
        obtain ⟨offset, eos, envelope, endAt⟩ := readFor_eos checked
        have count : trace.batches.length = batches.length := by
          simpa only [List.length_map] using congrArg List.length observations
        exact ⟨rfl, trace, offset, checked, readTraceFor_wire opened, originalSchema,
          observations, count ▸ eos, envelope, endAt⟩
      · contradiction

theorem emit_batch_error {K : Type} [IpcKind K] [DecidableEq K] {limits : Limits} {schema : Schema K} {batches : List Observation}
    {ordinal : Nat} {cause : Formats.Arrow.RecursiveSchema.Batch.Writer.Error}
    (failed : emitFor limits schema batches = .error (.batch ordinal cause)) :
    RecordFailure limits schema 0 batches ordinal cause := by
  cases serialized : serializeFor limits schema batches with
  | error original =>
    have same : original = .batch ordinal cause := by
      simpa [emitFor, serialized, bind, Except.bind] using failed
    exact serialize_batch_error (same ▸ serialized)
  | ok bytes =>
    cases checked : readFor K limits bytes with
    | error original =>
      simp [emitFor, serialized, checked, Except.mapError, bind, Except.bind] at failed
    | ok trace =>
      simp only [emitFor, serialized, checked, Except.mapError, bind, Except.bind] at failed
      split at failed <;> simp at failed

theorem emit_construction {K : Type} [IpcKind K] [DecidableEq K] {limits : Limits} {schema : Schema K} {batches : List Observation}
    {wire : KBytes} (written : emitFor limits schema batches = .ok wire) :
    Construction limits schema batches wire :=
  serialize_wire (emit_serialized written).1

end Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Stream.Writer
