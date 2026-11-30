module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.Layout.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Integer

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Internal (BasePass Cursor forWidth)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Internal (readColumnsWith readFieldWith readRecordsWith
  decodeRecordWith nextRecordWith RecordStep)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Internal

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

theorem unsigned_slot {width : IndexWidth} {node : FieldNode} {bitmap data : KBytes}
    {indices : Mixed.Signed.Indices}
    (wire : Mixed.Signed.IndexColumnWireWith false width node bitmap data indices)
    {row : Nat} {index : Int} (selected : indices[row]? = some (some index)) :
    ∃ word, Body.validAt bitmap row = some true ∧
      data.readLE (width.bytes * row) width.bytes = some word ∧
      word < 2 * Mixed.Signed.signBit width ∧ index = Int.ofNat word := by
  obtain ⟨valid, word, bitmapAt, wordAt, bound, observed⟩ := wire.cell_at selected
  cases valid with
  | false => simp at observed
  | true =>
    exact ⟨word, bitmapAt, wordAt, bound, by simpa [Mixed.Signed.indexValue] using observed⟩


private theorem width_field {bases : Many.Bases} (binding : Binding bases) :
    widthField binding.field = binding.1.field := by
  rcases binding with ⟨binding, signed⟩
  cases binding <;> rfl

private theorem binding_arity {bases : Many.Bases} (binding : Binding bases) :
    arity binding.field = Mixed.Signed.arity binding.1.field :=
  congrArg Mixed.Signed.arity (width_field binding)

private theorem read_field_wire {bases : Many.Bases} {body : KBytes} {position : Nat}
    {binding : Binding bases} {node : FieldNode} {descriptors : List Buffer} {observed : Mixed.Signed.ObservedColumn}
    (success : readFieldWith binding.2 body position node descriptors binding.1 = .ok observed) :
    ColumnWire bases body binding.field node descriptors observed := by
  have wire := Mixed.Signed.Internal.read_field_wire_with success
  rcases binding with ⟨binding, signed⟩
  cases binding with
  | plain field =>
    cases observed <;> exact wire
  | dictionary field width cells lookup => exact wire

private theorem columns_wire {bases : Many.Bases} {body : KBytes} {position : Nat}
    {bindings : List (Binding bases)} {nodes : List FieldNode} {descriptors : List Buffer}
    {columns : Mixed.Signed.Batch}
    (success : readColumnsWith id body position bindings nodes descriptors = .ok columns) :
    ColumnsWire bases body (bindings.map Binding.field) nodes descriptors columns := by
  induction bindings generalizing position nodes descriptors columns with
  | nil => cases nodes <;> cases descriptors <;> cases success; exact .nil
  | cons binding bindings ih =>
    cases nodes with
    | nil => contradiction
    | cons node nodes =>
      obtain ⟨observed, decoded, success⟩ := bind_ok success
      obtain ⟨rest, accepted, exactColumns⟩ := bind_ok success
      cases exactColumns
      rw [← binding_arity binding] at decoded accepted
      exact .cons (read_field_wire (binding := binding) decoded) (ih accepted)

theorem read_columns_first_failure {bases : Many.Bases} {body : KBytes} {position : Nat}
    {bindings : List (Binding bases)} {nodes : List FieldNode} {descriptors : List Buffer}
    {error : Mixed.Signed.Error} (failed : readColumnsWith id body position bindings nodes descriptors = .error error) :
    FirstFieldFailure body position bindings nodes descriptors error := by
  induction bindings generalizing position nodes descriptors with
  | nil =>
    cases nodes with
    | nil =>
      cases descriptors with
      | nil => contradiction
      | cons => cases failed; exact .extraBuffer
    | cons => cases failed; exact .extraNode
  | cons binding bindings ih =>
    cases nodes with
    | nil => cases failed; exact .missingNode
    | cons node nodes =>
      let count := Mixed.Signed.arity binding.1.field
      cases head : readFieldWith binding.2 body position node (descriptors.take count) binding.1 with
      | error cause =>
        dsimp only [count] at head
        simp [readColumnsWith, id, head, Bind.bind, Except.bind] at failed
        cases failed
        exact .here (by simpa only [binding_arity] using head)
      | ok observed =>
        dsimp only [count] at head
        cases tail : readColumnsWith id body (position + 1) bindings nodes
            (descriptors.drop (Mixed.Signed.arity binding.1.field)) with
        | ok =>
          simp [readColumnsWith, id, head, tail, Bind.bind, Except.bind, Pure.pure, Except.pure] at failed
        | error cause =>
          simp [readColumnsWith, id, head, tail, Bind.bind, Except.bind] at failed
          cases failed
          rw [← binding_arity binding] at head tail
          exact .later (read_field_wire (binding := binding) head) (ih tail)

theorem field_at {bases : Many.Bases} {body : KBytes} {fields : List IntegerMixedField}
    {nodes : List FieldNode} {descriptors : List Buffer} {batch : Mixed.Signed.Batch}
    (wire : ColumnsWire bases body fields nodes descriptors batch) {index : Nat}
    {field : IntegerMixedField} {node : FieldNode} {column : Mixed.Signed.ObservedColumn}
    (fieldAt : fields[index]? = some field) (nodeAt : nodes[index]? = some node)
    (columnAt : batch[index]? = some column) :
    ColumnWire bases body field node ((descriptors.drop (bufferIndex fields index)).take (arity field)) column := by
  induction wire generalizing index with
  | nil => simp at fieldAt
  | cons wire tail ih =>
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at fieldAt nodeAt columnAt
      subst field node column
      exact wire
    | succ index =>
      simp only [List.getElem?_cons_succ] at fieldAt nodeAt columnAt
      simpa only [bufferIndex, List.map_cons, Mixed.Signed.bufferIndex, arity, List.drop_drop, Nat.add_comm] using ih fieldAt nodeAt columnAt

theorem decode_first_field_failure {limits : Stream.Limits} {input : KBytes} {start : Nat}
    {bases : Many.Bases} {bindings : List (Binding bases)} {message : BatchMessage} {cause : Mixed.Signed.Error}
    (fieldError : match cause with | .stream _ => False | _ => True)
    (failed : decodeRecord limits input start bindings message = .error cause) :
    ∃ body, readBody limits.ipc input start message.bodyLength = .ok body ∧
      message.metadata.Fits (bindings.map (Mixed.Signed.layoutField ∘ widthField ∘ Binding.field)) body.len ∧
      FirstFieldFailure body 0 bindings message.metadata.nodes message.metadata.buffers cause := by
  unfold decodeRecord decodeRecordWith at failed
  cases opened : readBody limits.ipc input start message.bodyLength with
  | error error =>
    simp [opened, Except.mapError, Bind.bind, Except.bind] at failed
    subst cause
    exact False.elim fieldError
  | ok body =>
    simp [opened, Except.mapError, Bind.bind, Except.bind] at failed
    cases checked : validateBatch (bindings.map (Mixed.Signed.layoutField ∘ widthField ∘ Binding.field))
        message.metadata body with
    | error error =>
      simp [checked] at failed
      subst cause
      exact False.elim fieldError
    | ok frame =>
      simp [checked] at failed
      have fits := (validateBatch_iff ..).mp ⟨frame, checked⟩
      unfold validateBatch at checked
      simp [fits] at checked
      subst frame
      exact ⟨body, rfl, fits, read_columns_first_failure failed⟩

theorem decode_slice {limits : Stream.Limits} {input : KBytes} {start : Nat}
    {bases : Many.Bases} {bindings : List (Binding bases)} {message : BatchMessage} {batch : Mixed.Signed.Batch}
    (success : decodeRecord limits input start bindings message = .ok batch) :
    ∃ body, readBody limits.ipc input start message.bodyLength = .ok body ∧
      message.metadata.Fits (bindings.map (Mixed.Signed.layoutField ∘ widthField ∘ Binding.field)) body.len ∧
      ColumnsWire bases body (bindings.map Binding.field) message.metadata.nodes message.metadata.buffers batch := by
  unfold decodeRecord decodeRecordWith at success
  obtain ⟨body, readBodyOk, success⟩ := bind_ok success
  obtain ⟨frame, validated, decoded⟩ := bind_ok success
  have valid := mapError_ok validated
  have fits := (validateBatch_iff ..).mp ⟨frame, valid⟩
  unfold validateBatch at valid
  simp [fits] at valid
  subst frame
  exact ⟨body, mapError_ok readBodyOk, fits, columns_wire decoded⟩

private theorem decode_wire {limits : Stream.Limits} {input : KBytes} {start : Nat}
    {bases : Many.Bases} {bindings : List (Binding bases)} {message : BatchMessage} {batch : Mixed.Signed.Batch}
    (wf : input.wf = true)
    (success : decodeRecord limits input start bindings message = .ok batch) :
    RecordWire input start (bindings.map Binding.field) bases message batch := by
  obtain ⟨body, checked, fits, columns⟩ := decode_slice success
  have bytes := body_exact wf checked
  exact ⟨body, bytes.1, bytes.2, by simpa [List.map_map, Function.comp_def] using fits, columns⟩

private theorem next_record_wire {limits : Stream.Limits} {input : KBytes} {bases : Many.Bases}
    {bindings : List (Binding bases)} {perRow fuel rows : Nat} {cursor : Cursor} {result : Option RecordStep}
    (wf : input.wf = true) (success : nextRecord limits input bindings perRow fuel rows cursor = .ok result) :
    match result with
    | none => EnvelopeWire limits.ipc input.toList cursor.offset .eos
    | some accepted => fuel ≠ 0 ∧ RecordStepWire limits input (bindings.map Binding.field)
        bases perRow cursor rows accepted := by
  unfold nextRecord nextRecordWith at success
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
    {bindings : List (Binding bases)} (wf : input.wf = true) (perRow fuel rows : Nat) (cursor : Cursor) :
    let result := readRecordsWith input (nextRecord limits input bindings perRow) fuel rows cursor
    RecordsWire limits input bindings perRow fuel rows cursor result.1 result.2 := by
  dsimp only
  rw [readRecordsWith, Mixed.Signed.Internal.readRecordsUsing]
  cases next : nextRecord limits input bindings perRow fuel rows cursor with
  | error cause => exact .failed next
  | ok result =>
    have original := next_record_wire wf next
    cases result with
    | none => exact .marker original
    | some accepted =>
      cases fuel with
      | zero => exact False.elim (original.1 rfl)
      | succ more =>
        exact .record original.2 (records_wire wf perRow more accepted.rows accepted.next)
termination_by fuel

private theorem after_bases_wire {limits : Many.Limits} {input : KBytes} {fields : List IntegerMixedField}
    {pass : BasePass} (wf : input.wf = true) :
    let result := afterBases limits input fields pass
    AfterBasesWire limits input fields pass result.1 result.2 := by
  dsimp only [afterBases, AfterBasesWire]
  cases pass.failure with
  | some cause => exact ⟨rfl, rfl⟩
  | none =>
    cases prepared : prepare fields pass.seen.reverse pass.cursor (limits.stream.entries - pass.entries) with
    | error cause => exact ⟨rfl, rfl⟩
    | ok pair => exact records_wire wf _ _ _ _

theorem read_wire {limits : Many.Limits} {input : KBytes} {trace : Mixed.Integer.Trace}
    (success : Mixed.Integer.read limits input = .ok trace) : TraceWire limits input trace := by
  unfold Mixed.Integer.read at success
  obtain ⟨⟨fields, cursor⟩, opened, success⟩ := bind_ok success
  cases success
  obtain ⟨budget, wf, distinct, size, envelope, bytes, schema, work, rfl⟩ :=
    Mixed.Internal.open_schema_with_wire opened
  exact ⟨budget, wf, distinct, size, _, envelope, bytes, schema, work,
    Many.Internal.bases_wire wf _ _ _ _, rfl, after_bases_wire wf⟩

private theorem member_wire {limits : Stream.Limits} {input : KBytes} {bases : Many.Bases}
    {bindings : List (Binding bases)} {perRow fuel rows : Nat} {cursor : Cursor}
    {batches : List Mixed.Signed.Batch} {stop : Mixed.Signed.Termination}
    (wire : RecordsWire limits input bindings perRow fuel rows cursor batches stop)
    {batch : Mixed.Signed.Batch} (mem : batch ∈ batches) :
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

theorem batch_uses_schema {limits : Many.Limits} {input : KBytes} {trace : Mixed.Integer.Trace}
    (wire : TraceWire limits input trace) {batch : Mixed.Signed.Batch} (mem : batch ∈ trace.batches) :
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

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Integer
