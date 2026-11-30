module

public import Silmaril.Formats.Arrow.BodyCompression.Stream.Defs
import Silmaril.Formats.Arrow.BodyCompression.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.BodyCompression.Stream

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.BodyCompression.Stream
open Silmaril.Formats.Arrow.BodyCompression.Stream.Internal

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

private theorem record_sound {limits : BodyCompression.Stream.Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} {offset size : Nat} {available : Budget} {record : Record}
    (wf : input.wf = true)
    (schema : BodyCompression.readSchema limits.batch.observation.ipc (input.slice 8 schemaSize) = .ok fields)
    (envelope : readEnvelope limits.batch.observation.ipc input offset = .ok (.metadata size))
    (success : readRecord limits input fields offset size available = .ok record) :
    RecordWire limits input schemaSize fields offset available record := by
  unfold readRecord at success
  obtain ⟨metadata, metadataOk, success⟩ := bind_ok success
  obtain ⟨body, bodyOk, success⟩ := bind_ok success
  obtain ⟨prepared, preparedOk, success⟩ := bind_ok success
  have recordMeta := mapError_ok metadataOk
  unfold BodyCompression.Internal.openRecord at recordMeta
  obtain ⟨_, _, recordMeta⟩ := bind_ok recordMeta
  have bodyRead := mapError_ok bodyOk
  obtain ⟨_, _, declaredCap, _, _⟩ := (readBody_iff ..).mp bodyRead
  have cap := (body_exact wf bodyRead).1 ▸ declaredCap
  by_cases within : (Budget.charge fields metadata prepared).Within available
  · simp [within] at success
    obtain ⟨observed, decoded, success⟩ := bind_ok success
    cases success
    have preflight := mapError_ok preparedOk
    obtain ⟨batch, declarations, original, expanded⟩ :=
      BodyCompression.Internal.decodePrepared_sound (limits := available.apply limits.batch) schema (mapError_ok recordMeta)
        cap preflight (mapError_ok decoded)
    refine ⟨rfl, (readEnvelope_iff _ _ _ _ wf).mp envelope, metadata_exact wf envelope,
      declarations, within, expanded.symm, body, prepared, ?_⟩
    rw [original]
    exact ⟨bodyRead, (body_exact wf bodyRead).2, batch, preflight, rfl⟩
  · simp [within] at success

private theorem suffix_sound {limits : BodyCompression.Stream.Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} (wf : input.wf = true)
    (schema : BodyCompression.readSchema limits.batch.observation.ipc (input.slice 8 schemaSize) = .ok fields)
    (fuel ordinal offset : Nat) (available : Budget) :
    SuffixWire limits input schemaSize fields fuel ordinal offset available
      (readSuffix limits input fields fuel ordinal offset available).1
      (readSuffix limits input fields fuel ordinal offset available).2 := by
  rw [readSuffix]
  cases frame : readEnvelope limits.batch.observation.ipc input offset with
  | error cause => exact .envelopeError frame
  | ok envelope =>
    have wire := (readEnvelope_iff _ _ _ _ wf).mp frame
    cases envelope with
    | eos =>
      by_cases atEnd : offset + 8 = input.len
      · simpa [finish, atEnd] using SuffixWire.eos (schemaSize := schemaSize) (fields := fields)
          (fuel := fuel) (ordinal := ordinal) (available := available) wire atEnd
      · simpa [finish, atEnd] using SuffixWire.trailing (schemaSize := schemaSize) (fields := fields)
          (fuel := fuel) (ordinal := ordinal) (available := available) wire atEnd
    | metadata size =>
      cases fuel with
      | zero => exact .batchLimit wire
      | succ more =>
        cases decoded : readRecord limits input fields offset size available with
        | error cause => simpa [decoded] using
            SuffixWire.recordError (schemaSize := schemaSize) (fuel := more) (ordinal := ordinal) wire decoded
        | ok record =>
          have tail := suffix_sound wf schema more (ordinal + 1) record.endOffset (available.subtract record.charge)
          cases suffix : readSuffix limits input fields more (ordinal + 1) record.endOffset
              (available.subtract record.charge) with
          | mk rest stop =>
            rw [suffix] at tail
            simpa [decoded, suffix] using SuffixWire.record (record_sound wf schema frame decoded) tail
termination_by fuel

theorem read_sound {limits : BodyCompression.Stream.Limits} {input : KBytes} {trace : Trace}
    (success : BodyCompression.Stream.read limits input = .ok trace) : TraceWire limits input trace := by
  unfold BodyCompression.Stream.read at success
  obtain ⟨_, source, success⟩ := bind_ok success
  have valid : input.wf = true ∧ input.len ≤ limits.wireBytes := by
    unfold checkSource at source
    split at source
    · contradiction
    split at source
    · contradiction
    split at source
    · contradiction
    simp_all
  obtain ⟨envelope, envelopeOk, success⟩ := bind_ok success
  cases envelope with
  | eos => contradiction
  | metadata size =>
    obtain ⟨fields, schemaOk, success⟩ := bind_ok success
    have frame := mapError_ok envelopeOk
    have opened := mapError_ok schemaOk
    unfold BodyCompression.Internal.openSchema at opened
    obtain ⟨_, _, opened⟩ := bind_ok opened
    obtain ⟨_, _, opened⟩ := bind_ok opened
    have schema := mapError_ok opened
    cases result : readSuffix limits input fields limits.batch.observation.ipc.batches 0
        (8 + size) (Budget.ofLimits limits.batch) with
    | mk records stop =>
      simp [result, Pure.pure, Except.pure] at success
      subst trace
      refine ⟨valid.1, valid.2, size, (readEnvelope_iff _ _ _ _ valid.1).mp frame,
        metadata_exact valid.1 frame, schema, ?_⟩
      simpa [result] using suffix_sound valid.1 schema limits.batch.observation.ipc.batches 0
        (8 + size) (Budget.ofLimits limits.batch)

private theorem charge_add_within {charge rest available : Budget}
    (first : charge.Within available) (remaining : rest.Within (available.subtract charge)) :
    (charge.add rest).Within available := by
  unfold Budget.Within Budget.add Budget.subtract at *
  simp only at *
  omega

theorem suffix_bounds {limits : BodyCompression.Stream.Limits} {input : KBytes} {schemaSize fuel ordinal offset : Nat}
    {fields : List Field} {available : Budget} {records : List Record} {stop : Termination}
    (wire : SuffixWire limits input schemaSize fields fuel ordinal offset available records stop) :
    records.length ≤ fuel ∧ (totalCharge records).Within available := by
  induction wire with
  | record record _ ih =>
    exact ⟨Nat.succ_le_succ ih.1, charge_add_within record.chargeWithin ih.2⟩
  | _ => simp [totalCharge, Budget.Within]

end Silmaril.Proofs.Formats.Arrow.BodyCompression.Stream
