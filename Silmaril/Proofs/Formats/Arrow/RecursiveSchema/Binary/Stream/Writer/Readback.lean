module

public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Writer.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Writer.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer.Thms

@[expose] public section

namespace Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer

open Silmaril.Formats.Arrow.RecursiveSchema.Binary
open Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer
open Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer (eq_of_isEqv)

private theorem cell_exact {depth : Nat} {left right : Rows.Cell}
    (same : equalCell depth left right = true) : left = right := by
  induction depth generalizing left right with
  | zero => cases left <;> cases right <;> simp_all [equalCell]
  | succ depth ih =>
    cases left with
    | none => cases right <;> simp_all [equalCell]
    | some left =>
      cases right with
      | none => simp [equalCell] at same
      | some right =>
        cases left <;> cases right <;> simp_all only [equalCell, beq_iff_eq, Bool.false_eq_true,
          Option.some.injEq]
        · exact congrArg Rows.Value.struct (eq_of_isEqv ih same)
        · exact congrArg Rows.Value.list (eq_of_isEqv ih same)

private theorem batch_exact {depth : Nat} {left right : Observation}
    (same : equalBatch depth left right = true) : left = right := by
  obtain ⟨count, rows⟩ := Bool.and_eq_true_iff.mp same
  have exactRows := eq_of_isEqv (eq_of_isEqv cell_exact) rows
  have exactCount : left.rowCount = right.rowCount := beq_iff_eq.mp count
  cases left
  cases right
  simp_all

theorem agrees_exact {depth : Nat} {schema : Schema} {batches : List Observation} {trace : Stream.Trace}
    (same : agrees depth schema batches trace = true) :
    trace.schema = schema ∧
      trace.batches.map Formats.Arrow.RecursiveSchema.Stream.Completed.observed = batches := by
  obtain ⟨declaration, records⟩ := Bool.and_eq_true_iff.mp same
  exact ⟨(Formats.Arrow.RecursiveSchema.Writer.equalSchemaFor_exact declaration).symm,
    (eq_of_isEqv batch_exact records).symm⟩

theorem batch_wire {limits : Stream.Limits} {schema : Schema} {batch : Observation} {frame : KBytes}
    (written : serializeBatch limits schema batch = .ok frame) : BatchWire limits schema batch frame := by
  obtain ⟨plan, measured, encoded⟩ :=
    Formats.Arrow.RecursiveSchema.Batch.Writer.serializeWith_frame written
  exact ⟨plan, measured, Formats.Arrow.RecursiveSchema.Batch.Writer.encode_wire _ _, encoded⟩

theorem serialize_wire {limits : Stream.Limits} {schema : Schema} {batches : List Observation}
    {bytes : KBytes} (written : serialize limits schema batches = .ok bytes) :
    Construction limits schema batches bytes := by
  unfold serialize at written
  split at written
  · contradiction
  · rename_i count
    cases header : serializeSchema limits.schema schema with
    | error cause => simp [header, Except.mapError, bind, Except.bind] at written
    | ok schemaFrame =>
      cases records : Formats.Arrow.RecursiveSchema.Stream.Writer.writeRecordsWith
          (serializeBatch limits schema) 0 batches with
      | error cause => simp [header, records, Except.mapError, bind, Except.bind] at written
      | ok frames =>
        simp only [header, records, Except.mapError, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at written
        obtain ⟨budget, planned, measured, signed, cap, exactHeader⟩ :=
          Formats.Arrow.RecursiveSchema.Writer.serializeFrameWith_extent header
        have ordered := Formats.Arrow.RecursiveSchema.Stream.Writer.writeRecordsWith_wire records
        refine ⟨Nat.le_of_not_gt count, budget, frames, planned, measured, signed, cap,
          ordered.imp (fun _ _ => batch_wire), ?_⟩
        rw [← exactHeader]
        exact written.symm

theorem emit_wire {limits : Stream.Limits} {schema : Schema} {batches : List Observation}
    {bytes : KBytes} (written : emit limits schema batches = .ok bytes) :
    Construction limits schema batches bytes ∧ Readback limits schema batches bytes := by
  unfold emit at written
  cases serialized : serialize limits schema batches with
  | error cause => simp [serialized, bind, Except.bind] at written
  | ok out =>
    cases read : Stream.read limits out with
    | error cause => simp [serialized, read, Except.mapError, bind, Except.bind] at written
    | ok trace =>
      simp only [serialized, read, Except.mapError, bind, Except.bind] at written
      split at written
      · rename_i agreement
        cases Except.ok.inj written
        obtain ⟨declaration, observations⟩ := agrees_exact agreement
        obtain ⟨opened, ordinal, offset, ending⟩ := Stream.read_iff.mp read
        obtain ⟨count, envelope, exactEnd⟩ := Stream.readTrace_eos opened ending
        have batchCount : trace.batches.length = batches.length := by
          simpa only [List.length_map] using congrArg List.length observations
        rw [count, batchCount] at ending
        exact ⟨serialize_wire serialized, trace, offset, read, Stream.readTrace_wire opened,
          declaration, observations, ending, envelope, exactEnd⟩
      · contradiction

end Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer
