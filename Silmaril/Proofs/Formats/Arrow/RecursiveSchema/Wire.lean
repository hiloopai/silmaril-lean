module

public import Silmaril.Formats.Arrow.RecursiveSchema.Defs
import Silmaril.Formats.Arrow.Framing.Thms

@[expose] public section

namespace Silmaril.Proofs.Formats.Arrow.RecursiveSchema

open Silmaril.Formats.Arrow (EnvelopeWire readEnvelope readEnvelope_iff metadata_exact)
open Silmaril.Formats.Arrow.RecursiveSchema

private theorem readFieldsAt_wire {K : Type} [SchemaKind K] {bytes : KBytes} {depth : Nat}
    {readField : Nat → Nat → Except Error (Field K × Nat)}
    (fieldLaw : ∀ {position supplied field remaining},
      readField position supplied = .ok (field, remaining) →
      ∃ used, FieldWire bytes depth position field used ∧ remaining + used = supplied)
    {count word supplied fields remaining}
    (accepted : readFieldsAt bytes readField count word supplied = .ok (fields, remaining)) :
    ∃ used, FieldsWire bytes depth word count fields used ∧ remaining + used = supplied := by
  induction count generalizing word supplied fields remaining with
  | zero =>
    simp [readFieldsAt] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    exact ⟨0, .nil, rfl⟩
  | succ count ih =>
    simp only [readFieldsAt, bind, Except.bind] at accepted
    cases offset : Wire.fieldOffset bytes word with
    | error cause => simp [Except.mapError, offset] at accepted
    | ok position =>
      simp only [Except.mapError, offset] at accepted
      cases first : readField position supplied with
      | error cause => simp [first] at accepted
      | ok head =>
        obtain ⟨field, afterHead⟩ := head
        simp only [first] at accepted
        cases rest : readFieldsAt bytes readField count (word + 4) afterHead with
        | error cause => simp [rest] at accepted
        | ok tail =>
          obtain ⟨tailFields, afterTail⟩ := tail
          simp [rest, pure, Except.pure] at accepted
          obtain ⟨rfl, rfl⟩ := accepted
          obtain ⟨usedHead, headWire, headBudget⟩ := fieldLaw first
          obtain ⟨usedTail, tailWire, tailBudget⟩ := ih rest
          exact ⟨usedHead + usedTail, .cons offset headWire tailWire, by omega⟩

private theorem readFieldAt_wire {K : Type} [SchemaKind K] {bytes : KBytes} {field : Field K}
    {depth position supplied remaining}
    (accepted : readFieldAtFor bytes depth position supplied = .ok (field, remaining)) :
    ∃ used, FieldWire bytes depth position field used ∧ remaining + used = supplied := by
  induction depth generalizing position supplied field remaining with
  | zero => simp [readFieldAtFor] at accepted
  | succ depth ih =>
    cases supplied with
    | zero => simp [readFieldAtFor] at accepted
    | succ supplied =>
      simp only [readFieldAtFor, bind, Except.bind] at accepted
      cases headerRead : SchemaKind.header (K := K) bytes position with
      | error cause => simp [Except.mapError, headerRead] at accepted
      | ok header =>
        simp only [Except.mapError, headerRead] at accepted
        cases arity : SchemaKind.arity header.kind header.childrenCount with
        | false => simp [arity, throw] at accepted
        | true =>
          simp only [arity, Bool.not_true, Bool.false_eq_true, ite_false] at accepted
          cases childrenRead : readFieldsAt bytes (readFieldAtFor (K := K) bytes depth)
              header.childrenCount header.childrenFirst supplied with
          | error cause => simp [childrenRead] at accepted
          | ok result =>
            obtain ⟨children, afterChildren⟩ := result
            simp [childrenRead, pure, Except.pure] at accepted
            obtain ⟨rfl, rfl⟩ := accepted
            obtain ⟨used, childrenWire, budget⟩ := readFieldsAt_wire (fun h => ih h) childrenRead
            exact ⟨used + 1, .node headerRead arity childrenWire, by omega⟩

theorem readMessageFor_wire {K : Type} [SchemaKind K] {limits : Limits} {bytes : KBytes} {schema : Schema K}
    (accepted : readMessageFor K limits bytes = .ok schema) :
    SchemaWire limits bytes schema := by
  simp only [readMessageFor, bind, Except.bind] at accepted
  cases root : Wire.rootFields limits.ipc bytes with
  | error cause => simp [Except.mapError, root] at accepted
  | ok span =>
    obtain ⟨first, count⟩ := span
    simp only [Except.mapError, root] at accepted
    cases fieldsRead : readFieldsAt bytes (readFieldAtFor (K := K) bytes limits.depth)
        count first limits.ipc.fields with
    | error cause => simp [fieldsRead] at accepted
    | ok result =>
      obtain ⟨fields, remaining⟩ := result
      simp [fieldsRead, pure, Except.pure] at accepted
      subst schema
      obtain ⟨used, wire, budget⟩ := readFieldsAt_wire readFieldAt_wire fieldsRead
      exact ⟨first, count, used, root, wire, by omega⟩

private theorem readFieldsAt_replay {K : Type} [SchemaKind K] {bytes : KBytes}
    {depth word count : Nat} {fields : List (Field K)} {used : Nat}
    (wire : FieldsWire bytes depth word count fields used) :
    ∀ budget, used ≤ budget →
      readFieldsAt bytes (readFieldAtFor bytes depth) count word budget = .ok (fields, budget - used) := by
  apply FieldsWire.rec
    (motive_1 := fun depth position field used _ => ∀ budget, used ≤ budget →
      readFieldAtFor bytes depth position budget = .ok (field, budget - used))
    (motive_2 := fun depth word count fields used _ => ∀ budget, used ≤ budget →
      readFieldsAt bytes (readFieldAtFor bytes depth) count word budget = .ok (fields, budget - used)) _ _ _ wire
  · intro depth position header children used field arity _ replay budget enough
    cases budget with
    | zero => omega
    | succ remaining =>
      have child := replay remaining (by omega)
      simp [readFieldAtFor, bind, Except.bind, Except.mapError, field, arity, child, pure, Except.pure,
        Nat.succ_sub_succ_eq_sub]
  · intro depth word budget _
    simp [readFieldsAt]
  · intro depth word count position field fields head tail atWord _ _ replayHead replayTail budget enough
    have first := replayHead budget (by omega)
    have rest := replayTail (budget - head) (by omega)
    simp [readFieldsAt, bind, Except.bind, Except.mapError, atWord, first, rest, pure, Except.pure, Nat.sub_sub]

theorem readMessageFor_replay {K : Type} [SchemaKind K] {limits : Limits} {metadata : KBytes} {schema : Schema K}
    (wire : SchemaWire limits metadata schema) : readMessageFor K limits metadata = .ok schema := by
  obtain ⟨first, count, used, original, fields, bound⟩ := wire
  have decoded := readFieldsAt_replay fields limits.ipc.fields bound
  cases schema
  simp [readMessageFor, bind, Except.bind, Except.mapError, original, decoded, pure, Except.pure]

theorem readFrameFor_wire {K : Type} [SchemaKind K] {limits : Limits} {input : KBytes} {schema : Schema K} {next : Nat}
    (accepted : readFrameFor K limits input = .ok (schema, next)) :
    ∃ size, next = 8 + size ∧
      EnvelopeWire limits.ipc input.toList 0 (.metadata size) ∧
      (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
      SchemaWire limits (input.slice 8 size) schema := by
  unfold readFrameFor at accepted
  cases wf : input.wf
  · simp [wf, throw, bind, Except.bind] at accepted
  simp only [wf, Bool.not_true, Bool.false_eq_true, ite_false, bind, Except.bind] at accepted
  cases envelope : readEnvelope limits.ipc input 0 with
  | error cause => simp [Except.mapError, envelope] at accepted
  | ok result =>
    cases result with
    | eos => simp [Except.mapError, envelope, throw] at accepted
    | metadata size =>
      simp only [Except.mapError, envelope] at accepted
      cases parsed : readMessageFor K limits (input.slice 8 size) with
      | error cause => simp [parsed] at accepted
      | ok observed =>
        simp [parsed, pure, Except.pure] at accepted
        obtain ⟨rfl, rfl⟩ := accepted
        exact ⟨size, rfl, (readEnvelope_iff _ _ _ _ wf).mp envelope,
          metadata_exact wf envelope, readMessageFor_wire parsed⟩

end Silmaril.Proofs.Formats.Arrow.RecursiveSchema
