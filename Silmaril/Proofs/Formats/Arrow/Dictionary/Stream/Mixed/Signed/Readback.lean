module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Thms
import Silmaril.Formats.Arrow.Body.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.Layout.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Internal (BasePass Cursor forWidth)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Internal

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

theorem signed_word_exact {width : IndexWidth} {word : Nat} (fits : word < 2 * signBit width) :
    let sign := Int.ofNat (signBit width)
    let index := signedWord width word;
    -sign ≤ index ∧ index < sign ∧
      (word < signBit width → index = Int.ofNat word) ∧
      (signBit width ≤ word → index < 0 ∧ index + 2 * sign = Int.ofNat word) := by
  dsimp only
  unfold signedWord
  simp only [Int.ofNat_eq_natCast]
  split <;> omega

theorem index_cell_wire {signed : Bool} {width : IndexWidth} {bitmap data : KBytes} {row : Nat} {index : Option Int}
    (success : readIndexCellWith signed width bitmap data row = .ok index) :
    IndexCellWireWith signed width bitmap data row index := by
  unfold readIndexCellWith at success
  cases valid : Body.validAt bitmap row with
  | none => simp [valid, throw] at success
  | some bit =>
    cases read : data.readLE (width.bytes * row) width.bytes with
    | none => simp [valid, read, throw] at success
    | some word =>
      by_cases bounded : word < 2 * signBit width
      · refine ⟨bit, word, valid, read, bounded, ?_⟩
        simpa [valid, read, Nat.not_le.mpr bounded] using success.symm
      · simp [valid, read, Nat.le_of_not_gt bounded] at success

private theorem index_cells_wire {signed : Bool} {width : IndexWidth} {bitmap data : KBytes} {rows : List Nat}
    {indices : Mixed.Signed.Indices}
    (success : rows.mapM (readIndexCellWith signed width bitmap data) = .ok indices) :
    IndexCellsWireWith signed width bitmap data rows indices := by
  induction rows generalizing indices with
  | nil => cases success; trivial
  | cons row rows ih =>
    rw [List.mapM_cons] at success
    obtain ⟨_, head, rest⟩ := bind_ok success
    obtain ⟨_, tail, result⟩ := bind_ok rest
    cases result
    exact ⟨index_cell_wire head, ih tail⟩

theorem index_column_wire {signed : Bool} {width : IndexWidth} {node : FieldNode} {bitmap data : KBytes}
    {indices : Mixed.Signed.Indices} (success : readIndicesWith signed width node bitmap data = .ok indices) :
    IndexColumnWireWith signed width node bitmap data indices := by
  unfold readIndicesWith at success
  split at success
  · contradiction
  rename_i bitmapFits
  split at success
  · contradiction
  rename_i dataFits
  obtain ⟨_, decoded, result⟩ := bind_ok success
  split at result
  · contradiction
  rename_i nulls
  cases result
  exact ⟨Classical.not_not.mp bitmapFits, Classical.not_not.mp dataFits, index_cells_wire decoded,
    Classical.not_not.mp nulls⟩

private theorem expand_cell_reference {α : Type} (base : List (Option α)) (row : Nat) (index : Option Int) :
    (expandCell base.toArray row index).toOption = Mixed.Signed.referenceCell base index := by
  cases index with
  | none => rfl
  | some index =>
    simp only [expandCell, Mixed.Signed.referenceCell, List.getElem?_toArray]
    split
    · rfl
    · cases base[index.toNat]? <;> rfl

theorem expand_reference {α : Type} (base : List (Option α)) (indices : Mixed.Signed.Indices) (row : Nat) :
    (expandFrom base.toArray row indices).toOption = Mixed.Signed.referenceExpand base indices := by
  induction indices generalizing row with
  | nil => rfl
  | cons index indices ih =>
    have tail := ih (row + 1)
    unfold expandFrom Mixed.Signed.referenceExpand at tail ⊢
    simp only [List.zipIdx_cons, List.mapM_cons]
    rw [← expand_cell_reference base row index, ← tail]
    cases expandCell base.toArray row index <;>
      cases ((indices.zipIdx (row + 1)).mapM fun (value, position) =>
        expandCell base.toArray position value) <;> rfl

theorem read_field_wire_with {signed : Bool} {bases : Many.Bases} {body : KBytes} {position : Nat}
    {binding : Binding bases} {node : FieldNode} {descriptors : List Buffer} {observed : ObservedColumn}
    (success : readFieldWith signed body position node descriptors binding = .ok observed) :
    ColumnWireWith signed bases body binding.field node descriptors observed := by
  cases binding with
  | plain field =>
    unfold readFieldWith at success
    cases opened : Body.nextColumn body field.type descriptors with
    | none => simp [opened, throw] at success
    | some pair =>
      obtain ⟨buffers, rest⟩ := pair
      cases rest with
      | cons => simp [opened, throw] at success
      | nil =>
        simp only [opened] at success
        obtain ⟨values, decoded, result⟩ := bind_ok success
        cases result
        exact ⟨buffers, opened, (Body.readColumn_iff ..).mp (mapError_ok decoded)⟩
  | dictionary field width entries lookup =>
    cases descriptors with
    | nil => contradiction
    | cons bitmap descriptors =>
      cases descriptors with
      | nil => contradiction
      | cons data descriptors =>
        cases descriptors with
        | cons => contradiction
        | nil =>
          obtain ⟨indices, decoded, success⟩ := bind_ok success
          obtain ⟨values, expanded, result⟩ := bind_ok success
          cases result
          refine ⟨bitmap, data, entries.toList, rfl, lookup, index_column_wire (mapError_ok decoded), ?_⟩
          have checked := mapError_ok expanded
          rw [← Array.toArray_toList (xs := entries)] at checked
          rw [← expand_reference, checked]
          rfl

private theorem read_field_wire {bases : Many.Bases} {body : KBytes} {position : Nat}
    {binding : Binding bases} {node : FieldNode} {descriptors : List Buffer} {observed : ObservedColumn}
    (success : readField body position node descriptors binding = .ok observed) :
    ColumnWire bases body binding.field node descriptors observed :=
  read_field_wire_with success

private theorem columns_wire {bases : Many.Bases} {body : KBytes} {position : Nat}
    {bindings : List (Binding bases)} {nodes : List FieldNode} {descriptors : List Buffer}
    {columns : Mixed.Signed.Batch}
    (success : readColumns body position bindings nodes descriptors = .ok columns) :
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
      exact .cons (read_field_wire decoded) (ih accepted)

theorem read_columns_first_failure {bases : Many.Bases} {body : KBytes} {position : Nat}
    {bindings : List (Binding bases)} {nodes : List FieldNode} {descriptors : List Buffer}
    {error : Mixed.Signed.Error} (failed : readColumns body position bindings nodes descriptors = .error error) :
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
      cases head : readField body position node (descriptors.take (arity binding.field)) binding with
      | error cause =>
        unfold readField at head
        simp [readColumns, readColumnsWith, head, Bind.bind, Except.bind] at failed
        cases failed
        exact .here head
      | ok observed =>
        unfold readField at head
        cases tail : readColumns body (position + 1) bindings nodes (descriptors.drop (arity binding.field)) with
        | ok =>
          unfold readColumns at tail
          simp [readColumns, readColumnsWith, head, tail, Bind.bind, Except.bind, Pure.pure, Except.pure] at failed
        | error cause =>
          unfold readColumns at tail
          simp [readColumns, readColumnsWith, head, tail, Bind.bind, Except.bind] at failed
          cases failed
          exact .later (read_field_wire head) (ih tail)

theorem field_at {bases : Many.Bases} {body : KBytes} {fields : List SignedMixedField}
    {nodes : List FieldNode} {descriptors : List Buffer} {batch : Mixed.Signed.Batch}
    (wire : ColumnsWire bases body fields nodes descriptors batch) {index : Nat}
    {field : SignedMixedField} {node : FieldNode} {column : ObservedColumn}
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
      simpa only [bufferIndex, List.drop_drop, Nat.add_comm] using ih fieldAt nodeAt columnAt

private theorem index_cells_at {signed : Bool} {width : IndexWidth} {bitmap data : KBytes} {rows : List Nat}
    {indices : Mixed.Signed.Indices} (wire : IndexCellsWireWith signed width bitmap data rows indices)
    {position row : Nat} {index : Option Int} (rowAt : rows[position]? = some row)
    (indexAt : indices[position]? = some index) : IndexCellWireWith signed width bitmap data row index := by
  induction rows generalizing indices position with
  | nil => simp at rowAt
  | cons first rest ih =>
    cases indices with
    | nil => simp at indexAt
    | cons head tail =>
      cases position with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at rowAt indexAt
        subst row index
        exact wire.1
      | succ position =>
        exact ih wire.2 (by simpa only [List.getElem?_cons_succ] using rowAt)
          (by simpa only [List.getElem?_cons_succ] using indexAt)

private theorem index_cells_length {signed : Bool} {width : IndexWidth} {bitmap data : KBytes} {rows : List Nat}
    {indices : Mixed.Signed.Indices} (wire : IndexCellsWireWith signed width bitmap data rows indices) :
    indices.length = rows.length := by
  induction rows generalizing indices with
  | nil => cases indices <;> simp_all [IndexCellsWireWith]
  | cons row rows ih =>
    cases indices with
    | nil => cases wire
    | cons index indices => simp only [List.length_cons, ih wire.2]

theorem index_column_cell_at {signed : Bool} {width : IndexWidth} {node : FieldNode} {bitmap data : KBytes}
    {indices : Mixed.Signed.Indices} (wire : IndexColumnWireWith signed width node bitmap data indices)
    {row : Nat} {index : Option Int} (indexAt : indices[row]? = some index) :
    IndexCellWireWith signed width bitmap data row index := by
  have bound := (List.getElem?_eq_some_iff.mp indexAt).1
  rw [index_cells_length wire.2.2.1, List.length_range] at bound
  exact index_cells_at wire.2.2.1 (List.getElem?_range bound) indexAt

theorem decode_slice {limits : Stream.Limits} {input : KBytes} {start : Nat}
    {bases : Many.Bases} {bindings : List (Binding bases)} {message : BatchMessage} {batch : Mixed.Signed.Batch}
    (success : decodeRecord limits input start bindings message = .ok batch) :
    ∃ body, readBody limits.ipc input start message.bodyLength = .ok body ∧
      message.metadata.Fits ((bindings.map Binding.field).map layoutField) body.len ∧
      ColumnsWire bases body (bindings.map Binding.field) message.metadata.nodes message.metadata.buffers batch := by
  unfold decodeRecord decodeRecordWith at success
  obtain ⟨body, readBodyOk, success⟩ := bind_ok success
  obtain ⟨frame, validated, decoded⟩ := bind_ok success
  have valid := mapError_ok validated
  have fits := (validateBatch_iff ..).mp ⟨frame, valid⟩
  unfold validateBatch at valid
  simp [fits] at valid
  subst frame
  exact ⟨body, mapError_ok readBodyOk, by simpa [List.map_map, Function.comp_def] using fits, columns_wire decoded⟩

private theorem decode_wire {limits : Stream.Limits} {input : KBytes} {start : Nat}
    {bases : Many.Bases} {bindings : List (Binding bases)} {message : BatchMessage} {batch : Mixed.Signed.Batch}
    (wf : input.wf = true)
    (success : decodeRecord limits input start bindings message = .ok batch) :
    RecordWire input start (bindings.map Binding.field) bases message batch := by
  obtain ⟨body, checked, fits, columns⟩ := decode_slice success
  exact ⟨body, (body_exact wf checked).1, (body_exact wf checked).2, fits, columns⟩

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
    let result := readRecords limits input bindings perRow fuel rows cursor
    RecordsWire limits input bindings perRow fuel rows cursor result.1 result.2 := by
  dsimp only
  rw [readRecords, readRecordsWith, readRecordsUsing]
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

private theorem after_bases_wire {limits : Many.Limits} {input : KBytes} {fields : List SignedMixedField}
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

theorem read_wire {limits : Many.Limits} {input : KBytes} {trace : Mixed.Signed.Trace}
    (success : Mixed.Signed.read limits input = .ok trace) : TraceWire limits input trace := by
  unfold Mixed.Signed.read at success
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

theorem batch_uses_schema {limits : Many.Limits} {input : KBytes} {trace : Mixed.Signed.Trace}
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

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed
