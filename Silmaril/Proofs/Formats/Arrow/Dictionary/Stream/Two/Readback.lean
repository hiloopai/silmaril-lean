module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Two.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms
import Silmaril.Formats.Arrow.Body.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.Layout.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Two

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream
open Silmaril.Formats.Arrow.Dictionary.Stream.Two
open Silmaril.Formats.Arrow.Dictionary.Stream.Two.Internal

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

private theorem base_wire {limits : Stream.Limits} {input : KBytes} {fields : Fields}
    {previous : Option Side} {offset : Nat} {base : Base}
    (wf : input.wf = true) (success : loadBase limits input fields previous offset = .ok base) :
    BaseWire limits input (base.side.field fields).id offset base.next base.values ∧
      previous ≠ some base.side := by
  unfold loadBase at success
  obtain ⟨next, opened, success⟩ := bind_ok success
  cases next with
  | none => contradiction
  | some frame =>
    obtain ⟨size, message⟩ := frame
    cases kind : message.kind with
    | record => simp [kind, throw] at success
    | dictionary id delta =>
      simp only [kind] at success
      obtain ⟨side, _, success⟩ := bind_ok success
      cases delta with
      | true => contradiction
      | false =>
        by_cases fresh : previous ≠ some side
        · simp only [Bool.false_eq_true, ite_false, ite_eq_right fresh, Bind.bind, Except.bind,
            pure, Except.pure] at success
          cases loaded : Stream.Internal.readDictionary limits input (offset + 8 + size)
              (side.field fields) message with
          | error cause => simp [loaded, Except.mapError] at success
          | ok values =>
            simp [loaded, Except.mapError] at success
            subst base
            obtain ⟨baseKind, bound, column⟩ := Stream.Internal.dictionary_wire wf loaded
            exact ⟨⟨size, message, Stream.Internal.next_wire wf (mapError_ok opened),
              baseKind, bound, rfl, column⟩, fresh⟩
        · simp [Classical.not_not.mp fresh] at success

private theorem indices_wire {limits : Stream.Limits} {input : KBytes} {offset : Nat}
    {fields : Fields} {message : BatchMessage} {columns : Column × Column}
    (wf : input.wf = true) (success : readIndices limits input offset fields message = .ok columns) :
    IndicesWire input offset fields message columns := by
  unfold readIndices at success
  obtain ⟨body, readBodyOk, success⟩ := bind_ok success
  obtain ⟨frame, validated, success⟩ := bind_ok success
  have valid := mapError_ok validated
  have fits := (validateBatch_iff ..).mp ⟨frame, valid⟩
  unfold validateBatch at valid
  simp [fits] at valid
  subst frame
  obtain ⟨decoded, decodeOk, success⟩ := bind_ok success
  cases decoded with
  | nil => contradiction
  | cons first tail =>
    cases tail with
    | nil => contradiction
    | cons second tail =>
      cases tail with
      | cons third tail => contradiction
      | nil =>
        cases success
        have bytes := body_exact wf (mapError_ok readBodyOk)
        exact ⟨body, bytes.1, bytes.2, fits, (Body.readColumns_iff ..).mp (mapError_ok decodeOk)⟩

private theorem record_wire {limits : Stream.Limits} {input : KBytes} {offset rows : Nat}
    {fields : Fields} {dictionaries : Dictionaries} {message : BatchMessage}
    {batch : Two.Batch} (wf : input.wf = true)
    (success : readRecord limits input offset fields dictionaries.1.toArray dictionaries.2.toArray
      rows message = .ok batch) :
    message.metadata.rowCount ≤ rows ∧ RecordWire input offset fields dictionaries message batch := by
  unfold readRecord at success
  by_cases bound : message.metadata.rowCount ≤ rows
  · simp only [Nat.not_lt.mpr bound, ite_false, Bind.bind, Except.bind, pure, Except.pure] at success
    cases loaded : readIndices limits input offset fields message with
    | error cause => simp [loaded] at success
    | ok columns =>
      simp only [loaded] at success
      cases first : Stream.Internal.expandFrom dictionaries.1.toArray (columns.1.map int32?) 0 with
      | error cause => simp [first, Except.mapError] at success
      | ok firstValues =>
        cases second : Stream.Internal.expandFrom dictionaries.2.toArray (columns.2.map int32?) 0 with
        | error cause => simp [first, second, Except.mapError] at success
        | ok secondValues =>
          simp [first, second, Except.mapError] at success
          subst batch
          refine ⟨bound, ⟨⟨columns, indices_wire wf loaded, rfl, rfl⟩, ?_, ?_⟩⟩
          · rw [← expand_reference, first]
            rfl
          · rw [← expand_reference, second]
            rfl
  · simp [Nat.lt_of_not_ge bound, throw, Bind.bind, Except.bind] at success

private theorem finish_wire {limits : Stream.Limits} {input : KBytes}
    {ordinal offset : Nat} (wf : input.wf = true)
    (success : Stream.Internal.readNext limits input offset = .ok none) :
    Two.StopsAt limits input ordinal offset (finish input ordinal offset) := by
  have wire : Stream.StopsAt limits input ordinal offset (Stream.Internal.finish input ordinal offset) :=
    Stream.Internal.finish_wire wf success
  by_cases exactEnd : offset + 8 = input.len
  · simp only [Stream.Internal.finish, ite_eq_left exactEnd] at wire
    cases wire with
    | eos envelope endOfInput => simpa [finish, exactEnd] using
        (Two.StopsAt.eos envelope endOfInput :
          Two.StopsAt limits input ordinal offset (.eos offset))
  · simp [finish, exactEnd, Two.StopsAt.failed]

private theorem records_wire {limits : Stream.Limits} {input : KBytes} {fields : Fields}
    {dictionaries : Dictionaries} (wf : input.wf = true) (fuel ordinal offset rows : Nat) :
    let result := readRecords limits input fields dictionaries.1.toArray dictionaries.2.toArray
      fuel ordinal offset rows
    Two.RecordsWire limits input fields dictionaries fuel ordinal offset rows result.1 result.2 := by
  dsimp only
  rw [readRecords]
  cases next : Stream.Internal.readNext limits input offset with
  | error cause => exact .stop (.failed (.frame cause))
  | ok frame =>
    cases frame with
    | none => exact .stop (finish_wire wf next)
    | some pair =>
      obtain ⟨size, message⟩ := pair
      cases kind : message.kind with
      | dictionary id delta =>
        simp only [kind]
        exact .stop (.failed (afterBases fields id delta))
      | record =>
        simp only [kind]
        cases fuel with
        | zero => exact .stop (.failed (.frame .batchLimit))
        | succ more =>
          cases decoded : readRecord limits input (offset + 8 + size) fields dictionaries.1.toArray
              dictionaries.2.toArray rows message with
          | error cause => simpa [decoded] using
              (Two.RecordsWire.stop (.failed cause) :
                Two.RecordsWire limits input fields dictionaries (more + 1) ordinal offset rows []
                  (.failed ordinal offset cause))
          | ok batch =>
            obtain ⟨bound, observation⟩ := record_wire wf decoded
            have suffix := records_wire (fields := fields) (dictionaries := dictionaries) (limits := limits)
              wf more (ordinal + 1) (offset + 8 + size + message.bodyLength) (rows - message.metadata.rowCount)
            simpa [decoded] using
              Two.RecordsWire.record (Stream.Internal.next_wire wf next) kind bound observation suffix
termination_by fuel

private theorem other_side {before after : Side} (distinct : some before ≠ some after) :
    after = before.other := by
  cases before <;> cases after <;> simp_all [Side.other]

private theorem suffix_wire {limits : Stream.Limits} {input : KBytes} {fields : Fields}
    {offset : Nat} (wf : input.wf = true) :
    let trace := readAfterSchema limits input fields offset
    Two.SuffixWire limits input trace.fields offset trace.dictionaries trace.batches trace.termination := by
  dsimp only [readAfterSchema]
  cases firstLoaded : loadBase limits input fields none offset with
  | error cause => exact .none cause
  | ok first =>
    have firstWire := (base_wire wf firstLoaded).1
    cases secondLoaded : loadBase { limits with entries := limits.entries - first.values.length }
        input fields (some first.side) first.next with
    | error cause => simpa [secondLoaded] using
        (Two.SuffixWire.one firstWire :
          Two.SuffixWire limits input fields offset (first.side.inSchemaOrder (some first.values) none) []
            (.failed 1 first.next cause))
    | ok second =>
      have ⟨secondWire, fresh⟩ := base_wire wf secondLoaded
      rw [other_side fresh] at secondWire
      have records := records_wire (limits := limits) (fields := fields)
        (dictionaries := first.side.inSchemaOrder first.values second.values)
        wf limits.ipc.batches 2 second.next limits.totalRows
      simpa [secondLoaded] using Two.SuffixWire.two firstWire secondWire records

theorem read_wire {limits : Stream.Limits} {input : KBytes} {trace : Two.Trace}
    (success : Two.read limits input = .ok trace) : Two.TraceWire limits input trace := by
  unfold Two.read at success
  obtain ⟨⟨size, fields⟩, opened, success⟩ := bind_ok success
  by_cases distinct : fields.1.id ≠ fields.2.id
  · simp only [ite_eq_right distinct, Except.ok.injEq] at success
    subst trace
    obtain ⟨bound, wf, envelope, bytes, schema⟩ := Stream.Internal.openWith_wire (mapError_ok opened)
    exact ⟨bound, wf, distinct, size, envelope, bytes, schema, suffix_wire wf⟩
  · simp [Classical.not_not.mp distinct] at success

private theorem record_member {limits : Stream.Limits} {input : KBytes} {fields : Fields}
    {dictionaries : Dictionaries} {fuel ordinal offset rows : Nat} {batches : List Two.Batch}
    {stop : Two.Termination} {batch : Two.Batch}
    (wire : Two.RecordsWire limits input fields dictionaries fuel ordinal offset rows batches stop)
    (member : batch ∈ batches) :
    ∃ offset size message, MessageWire limits input offset size message ∧
      message.kind = .record ∧ RecordWire input (offset + 8 + size) fields dictionaries message batch := by
  induction wire with
  | stop => simp at member
  | record frame kind _ observation _ ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨_, _, _, frame, kind, observation⟩
    · exact ih tail

private theorem widen_entries {limits : Stream.Limits} {input : KBytes}
    {id : Int} {offset next used : Nat} {values : DictionaryValues}
    (wire : BaseWire { limits with entries := limits.entries - used } input id offset next values) :
    BaseWire limits input id offset next values := by
  obtain ⟨size, message, frame, kind, bound, next, values⟩ := wire.frame
  exact ⟨size, message, ⟨frame.envelope, frame.metadataBytes, frame.metadata⟩,
    kind, Nat.le_trans bound (Nat.sub_le ..), next, values⟩

theorem batch_uses_schema_ids {limits : Stream.Limits} {input : KBytes} {trace : Two.Trace}
    {batch : Two.Batch} (wire : Two.TraceWire limits input trace) (member : batch ∈ trace.batches) :
    ∃ first second firstOffset firstEnd secondOffset secondEnd recordOffset size message,
      trace.dictionaries = (some first, some second) ∧
      BaseWire limits input trace.fields.1.id firstOffset firstEnd first ∧
      BaseWire limits input trace.fields.2.id secondOffset secondEnd second ∧
      MessageWire limits input recordOffset size message ∧ message.kind = .record ∧
      RecordWire input (recordOffset + 8 + size) trace.fields (first, second) message batch := by
  obtain ⟨_, _, _, _, suffix⟩ := wire.schema
  generalize trace.dictionaries = dictionaries, trace.batches = batches,
    trace.termination = termination at *
  cases suffix with
  | none => simp at member
  | one => simp at member
  | @two side _ _ _ _ _ _ base other records =>
    obtain ⟨offset, size, message, frame, kind, observation⟩ := record_member records member
    have other := widen_entries other
    cases side with
    | first => exact ⟨_, _, _, _, _, _, offset, size, message, rfl, base, other, frame, kind, observation⟩
    | second => exact ⟨_, _, _, _, _, _, offset, size, message, rfl, other, base, frame, kind, observation⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Two
