module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Replacement

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream
open Silmaril.Formats.Arrow.Dictionary.Stream.Replacement
open Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Internal

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

theorem apply_toList (update : Update) (current : Array (Option String))
    (entries : DictionaryValues) :
    (update.apply current entries).toList = update.values current.toList entries := by
  cases update <;> simp [Update.apply, Update.values]

private theorem apply_size (update : Update) (current : Array (Option String))
    (entries : DictionaryValues) :
    (update.apply current entries).size = update.retained current.size + entries.length := by
  rw [Array.size_eq_length_toList, apply_toList]
  cases update <;> simp [Update.values, Update.retained]

theorem generation_lookup {generation : Nat} {dictionary : DictionaryValues}
    {preceding following : List Event} {observed : Nat} {batch : Batch}
    (wire : ReferencePrefix generation dictionary (preceding ++ .record observed batch :: following)) :
    observed = (replay generation dictionary preceding).1 ∧
      referenceExpand (replay generation dictionary preceding).2 batch.indices = some batch.values := by
  induction preceding generalizing generation dictionary with
  | nil => exact ⟨wire.1, wire.2.1⟩
  | cons event rest ih =>
    cases event with
    | dictionary _ _ => exact ih wire
    | record _ _ => exact ih wire.2.2

private theorem values_wire {limits : Replacement.Limits} {input : KBytes} {bodyStart : Nat}
    {message : BatchMessage} {retained current decoded work : Nat} {entries : DictionaryValues}
    (wf : input.wf = true)
    (success : readValues limits input bodyStart message retained current decoded work = .ok entries) :
    ValuesWire limits input bodyStart message retained current decoded work entries := by
  unfold readValues at success
  obtain ⟨_, budget, success⟩ := bind_ok success
  unfold checkValueBudget at budget
  split at budget
  · contradiction
  split at budget
  · contradiction
  split at budget
  · contradiction
  obtain ⟨column, parsed, success⟩ := bind_ok success
  cases success
  exact ⟨Nat.le_of_not_gt ‹_›, Nat.le_of_not_gt ‹_›, Nat.le_of_not_gt ‹_›,
    column, Stream.Internal.column_wire wf (mapError_ok parsed), rfl⟩

private theorem values_length {limits : Replacement.Limits} {input : KBytes} {bodyStart : Nat}
    {message : BatchMessage} {retained current decoded work : Nat} {entries : DictionaryValues}
    (wire : ValuesWire limits input bodyStart message retained current decoded work entries) :
    entries.length = message.metadata.rowCount := by
  obtain ⟨column, bytes, rfl⟩ := wire.values
  simpa only [List.length_map] using bytes.length

private theorem finish_wire {limits : Replacement.Limits} {input : KBytes} {ordinal offset : Nat}
    (wf : input.wf = true) (ended : Stream.Internal.readNext limits.stream input offset = .ok none) :
    StopWire limits input ordinal offset (finish input ordinal offset) := by
  unfold finish
  have checked := Stream.Internal.finish_wire (ordinal := ordinal) wf ended
  generalize Stream.Internal.finish input ordinal offset = terminal at checked ⊢
  cases checked with
  | eos wire marker => exact ⟨rfl, marker, wire⟩
  | failed _ => exact ⟨rfl, rfl⟩

private theorem loaded_wire {limits : Replacement.Limits} {input : KBytes} {bodyStart : Nat}
    {field : Dictionary.Field} {message : BatchMessage} {entries : DictionaryValues}
    (wf : input.wf = true)
    (success : loadBase limits input bodyStart field message = .ok entries) :
    message.kind = .dictionary field.id false ∧
      ValuesWire limits input bodyStart message 0 0 limits.decodedEntries limits.dictionaryWork entries := by
  unfold loadBase at success
  cases kind : message.kind with
  | record => simp [kind] at success
  | dictionary id delta =>
    simp only [kind] at success
    by_cases same : field.id = id
    · subst id
      cases delta with
      | false => exact ⟨rfl, values_wire wf (by simpa using success)⟩
      | true => simp at success
    · simp [same] at success

private theorem readBase_empty {limits : Replacement.Limits} {input : KBytes}
    {field : Dictionary.Field} {offset : Nat}
    (success : readBase limits input field offset = .ok none) :
    Stream.Internal.readNext limits.stream input offset = .ok none := by
  unfold readBase at success
  obtain ⟨next, parsed, success⟩ := bind_ok success
  cases next with
  | none => exact mapError_ok parsed
  | some pair =>
    obtain ⟨_, _⟩ := pair
    obtain ⟨_, _, success⟩ := bind_ok success
    simp [Pure.pure, Except.pure] at success

private theorem readBase_wire {limits : Replacement.Limits} {input : KBytes} {offset size : Nat}
    {field : Dictionary.Field} {message : BatchMessage} {entries : DictionaryValues}
    (wf : input.wf = true)
    (success : readBase limits input field offset = .ok (some (size, message, entries))) :
    MessageWire limits.stream input offset size message ∧ message.kind = .dictionary field.id false ∧
      ValuesWire limits input (offset + 8 + size) message 0 0 limits.decodedEntries limits.dictionaryWork entries := by
  unfold readBase at success
  obtain ⟨next, parsed, success⟩ := bind_ok success
  cases next with
  | none => simp [Pure.pure, Except.pure] at success
  | some pair =>
    obtain ⟨bytes, metadata⟩ := pair
    obtain ⟨decoded, loaded, success⟩ := bind_ok success
    change Except.ok (some (bytes, metadata, decoded)) = _ at success
    simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at success
    obtain ⟨rfl, rfl, rfl⟩ := success
    exact ⟨Stream.Internal.next_wire wf (mapError_ok parsed), loaded_wire wf loaded⟩

private def StepWire (limits : Replacement.Limits) (input : KBytes) (field : Dictionary.Field)
    (cursor : Cursor) : Step cursor → Prop
  | .stop termination => StopWire limits input cursor.ordinal cursor.offset termination
  | .next event after _ => EventWire limits input field cursor event after

private theorem step_wire {limits : Replacement.Limits} {input : KBytes} {field : Dictionary.Field}
    {cursor : Cursor} (wf : input.wf = true) :
    StepWire limits input field cursor (step limits input field cursor) := by
  unfold step
  cases next : Stream.Internal.readNext limits.stream input cursor.offset with
  | error => exact ⟨rfl, rfl⟩
  | ok nextFrame =>
    cases nextFrame with
    | none => exact finish_wire wf next
    | some pair =>
      obtain ⟨size, message⟩ := pair
      have wire := Stream.Internal.next_wire wf next
      cases kind : message.kind with
      | record =>
        simp only [kind]
        split
        · exact ⟨rfl, rfl⟩
        · rename_i more count
          cases decoded : Stream.Internal.readRecord limits.stream input
              (cursor.offset + 8 + size) field cursor.dictionary cursor.rows message with
          | error => exact ⟨rfl, rfl⟩
          | ok batch =>
            have ok : Stream.Internal.readRecord limits.stream input (cursor.offset + 8 + size)
                field cursor.dictionary.toList.toArray cursor.rows message = .ok batch := by
              simpa only [Array.toArray_toList] using decoded
            obtain ⟨bound, indices, expanded⟩ := Stream.Internal.record_wire wf ok
            exact .record wire kind count bound indices expanded
      | dictionary id delta =>
        simp only [kind]
        split
        · exact ⟨rfl, rfl⟩
        · rename_i wrong
          have same : id = field.id := (Decidable.not_not.mp wrong).symm
          split
          · exact ⟨rfl, rfl⟩
          · rename_i more count
            cases decoded : readValues limits input (cursor.offset + 8 + size) message
                ((Update.ofDelta delta).retained cursor.dictionary.size)
                cursor.dictionary.size cursor.decoded cursor.work with
            | error => exact ⟨rfl, rfl⟩
            | ok entries =>
              exact .dictionary wire (by rw [kind, same]) count (values_wire wf decoded)

private theorem tail_wire_aux {limits : Replacement.Limits} {input : KBytes} {field : Dictionary.Field}
    (wf : input.wf = true) (cursor : Cursor) (reversed : List Event) :
    ∃ events, (readTail limits input field cursor reversed).1 = reversed.reverse ++ events ∧
      TailWire limits input field cursor events (readTail limits input field cursor reversed).2 := by
  have interpreted := step_wire (limits := limits) (field := field) (cursor := cursor) wf
  rw [readTail]
  cases transition : step limits input field cursor with
  | stop termination =>
    rw [transition] at interpreted
    exact ⟨[], by simp, .stop transition interpreted⟩
  | next event after decreases =>
    rw [transition] at interpreted
    obtain ⟨events, ordered, suffix⟩ :=
      tail_wire_aux (limits := limits) (field := field) wf after (event :: reversed)
    exact ⟨event :: events, by simpa [List.reverse_cons, List.append_assoc] using ordered,
      .next transition interpreted suffix⟩
termination_by cursor.fuel

private theorem tail_wire {limits : Replacement.Limits} {input : KBytes} {field : Dictionary.Field}
    (wf : input.wf = true) (cursor : Cursor) :
    TailWire limits input field cursor (readTail limits input field cursor []).1
      (readTail limits input field cursor []).2 := by
  obtain ⟨events, ordered, wire⟩ := tail_wire_aux (limits := limits) (field := field) wf cursor []
  rw [ordered]
  exact wire

private theorem suffix_wire {limits : Replacement.Limits} {input : KBytes}
    {field : Dictionary.Field} {offset : Nat} (wf : input.wf = true) :
    let trace := readAfterSchema limits input field offset
    SuffixWire limits input trace.field offset trace.base trace.events trace.termination := by
  dsimp only [readAfterSchema]
  cases decoded : readBase limits input field offset with
  | error cause => exact .refused decoded
  | ok frame =>
    cases frame with
    | none => exact .schemaOnly decoded (finish_wire wf (readBase_empty decoded))
    | some frame =>
      obtain ⟨size, message, entries⟩ := frame
      obtain ⟨wire, kind, values⟩ := readBase_wire wf decoded
      exact .loaded wire kind values (tail_wire wf (baseCursor limits offset size message entries))

theorem read_wire {limits : Replacement.Limits} {input : KBytes} {trace : Replacement.Trace}
    (success : Replacement.read limits input = .ok trace) : Replacement.TraceWire limits input trace := by
  unfold Replacement.read at success
  obtain ⟨⟨size, field⟩, opened, success⟩ := bind_ok success
  cases success
  have schema := Stream.Internal.openSchemaFor_wire opened
  exact ⟨size, schema, suffix_wire schema.source⟩

private theorem stop_ordinal {limits : Replacement.Limits} {input : KBytes} {ordinal offset : Nat}
    {termination : Replacement.Termination}
    (wire : StopWire limits input ordinal offset termination) : termination.AtOrdinal ordinal := by
  cases termination with
  | eos => trivial
  | failed => exact wire.1

private theorem tail_summary {limits : Replacement.Limits} {input : KBytes} {field : Dictionary.Field}
    {cursor : Cursor} {events : List Event} {termination : Replacement.Termination}
    (wire : TailWire limits input field cursor events termination) :
    ReferencePrefix cursor.generation cursor.dictionary.toList events ∧
      termination.AtOrdinal (cursor.ordinal + events.length) ∧
      decodedEntries events ≤ cursor.decoded ∧ dictionaryWork cursor.dictionary.size events ≤ cursor.work := by
  induction wire with
  | stop _ wire =>
    exact ⟨trivial, by simpa using stop_ordinal wire, Nat.zero_le _, Nat.zero_le _⟩
  | next _ wire _ ih =>
    cases wire with
    | record _ _ _ _ _ expanded =>
      obtain ⟨reference, ordinal, entries, work⟩ := ih
      exact ⟨⟨rfl, expanded, reference⟩,
        by simpa [Cursor.advance, Nat.add_right_comm, Nat.add_assoc] using ordinal, entries, work⟩
    | dictionary _ _ _ values =>
      have length := values_length values
      obtain ⟨reference, ordinal, decoded, work⟩ := ih
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [ReferencePrefix, Cursor.update, apply_toList] using reference
      · simpa [Cursor.update, Cursor.advance, Nat.add_right_comm, Nat.add_assoc] using ordinal
      · simp only [Cursor.update] at decoded
        simp only [decodedEntries, length]
        have bound := values.decodeBound
        omega
      · simp only [Cursor.update, apply_size, length] at work
        simp only [dictionaryWork, length]
        have bound := values.workBound
        omega

theorem trace_summary {limits : Replacement.Limits} {input : KBytes} {trace : Replacement.Trace}
    (wire : Replacement.TraceWire limits input trace) :
    ReferencePrefix 0 (trace.base.getD []) trace.events ∧
      trace.termination.AtOrdinal (trace.base.toList.length + trace.events.length) ∧
      (trace.base.getD []).length + decodedEntries trace.events ≤ limits.decodedEntries ∧
      (trace.base.getD []).length + dictionaryWork (trace.base.getD []).length trace.events ≤
        limits.dictionaryWork := by
  obtain ⟨_, _, suffix⟩ := wire
  generalize trace.base = base, trace.events = events, trace.termination = termination at *
  cases suffix with
  | refused => simp [ReferencePrefix, Replacement.Termination.AtOrdinal, decodedEntries, dictionaryWork]
  | schemaOnly _ stopped =>
    exact ⟨trivial, stop_ordinal stopped, Nat.zero_le _, Nat.zero_le _⟩
  | loaded _ _ values suffix =>
    have length := values_length values
    have decodeBound := values.decodeBound
    have workBound := values.workBound
    obtain ⟨refined, ordinal, decoded, work⟩ := tail_summary suffix
    refine ⟨?_, ordinal, ?_, ?_⟩
    · simpa [baseCursor] using refined
    · simp only [baseCursor, ← length] at decoded
      simp only [Option.getD_some]
      omega
    · simp only [baseCursor, List.size_toArray, ← length] at work workBound
      simp only [Option.getD_some]
      omega

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Replacement
