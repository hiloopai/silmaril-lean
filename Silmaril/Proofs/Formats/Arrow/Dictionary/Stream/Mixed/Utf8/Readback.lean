module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms
import Silmaril.Formats.Arrow.Body.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.Layout.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Utf8

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Internal (BasePass Cursor forWidth)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Internal

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

private theorem route_wire {bases : Many.Bases} {binding : Binding bases} {position : Nat}
    {node : FieldNode} {buffers : Body.ColumnBuffers} {physical : Column} {observed : ObservedColumn}
    (wire : Body.ColumnWire node buffers physical)
    (success : route binding position physical = .ok observed) :
    ColumnWire bases binding.field node buffers observed := by
  cases binding with
  | plain field => cases success; exact wire
  | dictionary field entries lookup =>
    unfold route at success
    obtain ⟨values, expanded, result⟩ := bind_ok success
    cases result
    refine ⟨physical, entries.toList, wire, rfl, lookup, ?_⟩
    have checked := mapError_ok expanded
    rw [← Array.toArray_toList (xs := entries)] at checked
    rw [← Stream.expand_reference, checked]
    rfl

private theorem columns_wire {bases : Many.Bases} {body : KBytes} {position : Nat}
    {bindings : List (Binding bases)} {nodes : List FieldNode} {descriptors : List Buffer}
    {columns : Mixed.Utf8.Batch}
    (success : readColumns body position bindings nodes descriptors = .ok columns) :
    ColumnsWire bases body (bindings.map Binding.field) nodes descriptors columns := by
  induction bindings generalizing position nodes descriptors columns with
  | nil => cases nodes <;> cases descriptors <;> cases success; exact .nil
  | cons binding bindings ih =>
    cases nodes with
    | nil => contradiction
    | cons node nodes =>
      unfold readColumns at success
      cases opened : Body.nextColumn body binding.field.physical.type (descriptors.take (arity binding.field)) with
      | none => simp [opened, throw] at success
      | some pair =>
        obtain ⟨buffers, remaining⟩ := pair
        cases remaining with
        | cons => simp [opened, throw] at success
        | nil =>
          simp only [opened] at success
          obtain ⟨physical, decoded, success⟩ := bind_ok success
          obtain ⟨observed, routed, success⟩ := bind_ok success
          obtain ⟨rest, accepted, exactColumns⟩ := bind_ok success
          cases exactColumns
          exact .cons opened (route_wire ((Body.readColumn_iff ..).mp (mapError_ok decoded)) routed) (ih accepted)

theorem field_at {bases : Many.Bases} {body : KBytes} {fields : List MixedFlatField}
    {nodes : List FieldNode} {descriptors : List Buffer} {batch : Mixed.Utf8.Batch}
    (wire : ColumnsWire bases body fields nodes descriptors batch) {index : Nat}
    {field : MixedFlatField} {node : FieldNode} {column : ObservedColumn}
    (fieldAt : fields[index]? = some field) (nodeAt : nodes[index]? = some node)
    (columnAt : batch[index]? = some column) :
    ∃ buffers, Body.nextColumn body field.physical.type
      ((descriptors.drop (bufferIndex fields index)).take (arity field)) = some (buffers, []) ∧
      ColumnWire bases field node buffers column := by
  induction wire generalizing index with
  | nil => simp at fieldAt
  | cons span wire tail ih =>
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at fieldAt nodeAt columnAt
      subst field node column
      exact ⟨_, span, wire⟩
    | succ index =>
      simp only [List.getElem?_cons_succ] at fieldAt nodeAt columnAt
      obtain ⟨buffers, bytes, columnWire⟩ := ih fieldAt nodeAt columnAt
      exact ⟨buffers, by simpa only [bufferIndex, List.drop_drop, Nat.add_comm] using bytes, columnWire⟩

private theorem decode_wire {limits : Stream.Limits} {input : KBytes} {start : Nat}
    {bases : Many.Bases} {bindings : List (Binding bases)} {message : BatchMessage} {batch : Mixed.Utf8.Batch}
    (wf : input.wf = true)
    (success : decodeRecord limits input start bindings message = .ok batch) :
    RecordWire input start (bindings.map Binding.field) bases message batch := by
  unfold decodeRecord at success
  obtain ⟨body, readBodyOk, success⟩ := bind_ok success
  obtain ⟨frame, validated, decoded⟩ := bind_ok success
  have valid := mapError_ok validated
  have fits := (validateBatch_iff ..).mp ⟨frame, valid⟩
  unfold validateBatch at valid
  simp [fits] at valid
  subst frame
  have bytes := body_exact wf (mapError_ok readBodyOk)
  exact ⟨body, bytes.1, bytes.2, by simpa [List.map_map, Function.comp_def] using fits, columns_wire decoded⟩

private theorem next_record_wire {limits : Stream.Limits} {input : KBytes} {bases : Many.Bases}
    {bindings : List (Binding bases)} {fuel rows : Nat} {cursor : Cursor} {result : Option RecordStep}
    (wf : input.wf = true) (success : nextRecord limits input bindings fuel rows cursor = .ok result) :
    match result with
    | none => EnvelopeWire limits.ipc input.toList cursor.offset .eos
    | some accepted => fuel ≠ 0 ∧ RecordStepWire limits input (bindings.map Binding.field)
        bases cursor rows accepted := by
  unfold nextRecord at success
  obtain ⟨frame, opened, success⟩ := bind_ok success
  have wire := Many.Internal.next_record_frame_wire wf (mapError_ok opened)
  cases frame with
  | none => cases success; exact wire
  | some pair =>
    obtain ⟨size, message⟩ := pair
    obtain ⟨hasFuel, original, kind⟩ := wire
    dsimp only at success
    split at success
    · contradiction
    rename_i rowsBound
    split at success
    · contradiction
    rename_i workBound
    obtain ⟨batch, decoded, success⟩ := bind_ok success
    cases success
    exact ⟨hasFuel, size, message, original, kind, decode_wire wf decoded,
      Nat.le_of_not_gt rowsBound, rfl, Nat.le_of_not_gt workBound, rfl⟩

private theorem records_wire {limits : Stream.Limits} {input : KBytes} {bases : Many.Bases}
    {bindings : List (Binding bases)} (wf : input.wf = true) (fuel rows : Nat) (cursor : Cursor) :
    let result := readRecords limits input bindings fuel rows cursor
    RecordsWire limits input bindings fuel rows cursor result.1 result.2 := by
  dsimp only
  rw [readRecords]
  cases next : nextRecord limits input bindings fuel rows cursor with
  | error cause => exact .failed next
  | ok result =>
    have original := next_record_wire wf next
    cases result with
    | none => exact .marker original
    | some accepted =>
      cases fuel with
      | zero => exact False.elim (original.1 rfl)
      | succ more =>
        exact .record original.2 (records_wire wf more accepted.rows accepted.next)
termination_by fuel

private theorem after_bases_wire {limits : Many.Limits} {input : KBytes} {fields : List MixedFlatField}
    {pass : BasePass} (wf : input.wf = true) :
    let result := afterBases limits input fields pass
    AfterBasesWire limits input fields pass result.1 result.2 := by
  dsimp only [afterBases, AfterBasesWire]
  cases pass.failure with
  | some cause => exact ⟨rfl, rfl⟩
  | none =>
    cases prepared : prepare fields pass.seen.reverse pass.cursor (limits.stream.entries - pass.entries) with
    | error cause => exact ⟨rfl, rfl⟩
    | ok pair => exact records_wire wf _ _ _

theorem read_wire {limits : Many.Limits} {input : KBytes} {trace : Mixed.Utf8.Trace}
    (success : Mixed.Utf8.read limits input = .ok trace) : TraceWire limits input trace := by
  unfold Mixed.Utf8.read at success
  obtain ⟨⟨fields, cursor⟩, opened, success⟩ := bind_ok success
  cases success
  obtain ⟨budget, wf, distinct, size, envelope, bytes, schema, work, rfl⟩ :=
    Mixed.Internal.open_schema_with_wire opened
  exact ⟨budget, wf, distinct, size, _, envelope, bytes, schema, work,
    Many.Internal.bases_wire wf _ _ _ _, rfl, after_bases_wire wf⟩

private theorem member_wire {limits : Stream.Limits} {input : KBytes} {bases : Many.Bases}
    {bindings : List (Binding bases)} {fuel rows : Nat} {cursor : Cursor}
    {batches : List Mixed.Utf8.Batch} {stop : Mixed.Utf8.Termination}
    (wire : RecordsWire limits input bindings fuel rows cursor batches stop)
    {batch : Mixed.Utf8.Batch} (mem : batch ∈ batches) :
    ∃ offset size message, MessageWire limits input offset size message ∧ message.kind = .record ∧
      RecordWire input (offset + 8 + size) (bindings.map Binding.field) bases message batch := by
  induction wire with
  | failed => simp at mem
  | marker => simp at mem
  | record original _ ih =>
    rcases List.mem_cons.mp mem with same | later
    · subst batch
      obtain ⟨size, message, frame, kind, columns, _⟩ := original
      exact ⟨_, size, message, frame, kind, columns⟩
    · exact ih later

theorem batch_uses_schema {limits : Many.Limits} {input : KBytes} {trace : Mixed.Utf8.Trace}
    (wire : TraceWire limits input trace) {batch : Mixed.Utf8.Batch} (mem : batch ∈ trace.batches) :
    ∃ offset size message,
      MessageWire (forWidth limits trace.fields.length) input offset size message ∧ message.kind = .record ∧
      RecordWire input (offset + 8 + size) trace.fields trace.bases message batch := by
  obtain ⟨_, pass, _, _, _, _, _, bases, after⟩ := wire.schema
  unfold AfterBasesWire at after
  split at after
  · simp [after.1] at mem
  · cases prepared : prepare trace.fields pass.seen.reverse pass.cursor (limits.stream.entries - pass.entries) with
    | error cause =>
      rw [prepared] at after
      simp [after.1] at mem
    | ok pair =>
      obtain ⟨bindings, cursor⟩ := pair
      rw [prepared] at after
      have member := member_wire after mem
      rwa [bindings.property, ← bases] at member

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Utf8
