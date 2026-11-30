module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms
import Silmaril.Formats.Arrow.Body.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.Layout.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values

open Silmaril.Formats
open Silmaril.Formats.Arrow hiding Error Limits
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream hiding Batch ColumnWire Error Limits Trace
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Internal (BasePass BaseStep Cursor forWidth nextBaseWith readBaseBodyWith readBasesWith)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Internal (readRecordsWith decodeRecordWith nextRecordWith RecordStep)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Internal

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

theorem read_base_wire {limits : Stream.Limits} {input : KBytes} {start : Nat}
    {message : BatchMessage} {kind : Arrow.FieldType} {values : TypedColumn}
    (wf : input.wf = true) (success : readBase limits input start message kind = .ok values) :
    values.kind = kind ∧ Stream.ColumnWire input start message (baseField kind) values.cells := by
  unfold readBase at success
  cases read : Stream.Internal.readColumn limits input start message (baseField kind) with
  | error cause => simp [read, Except.map] at success
  | ok cells =>
    simp [read, Except.map] at success
    subst values
    exact ⟨rfl, Stream.Internal.column_wire wf read⟩

private theorem base_body_wire {limits : Stream.Limits} {input : KBytes} {fields : List MixedValueField}
    {seen : Bases} {cursor : Cursor} {entries size : Nat} {message : BatchMessage}
    {field : Dictionary.Field} {kind : Arrow.FieldType} {id : Int} {delta : Bool} {base : BaseStep TypedColumn}
    (wf : input.wf = true) (wire : MessageWire limits input cursor.offset size message)
    (tag : message.kind = .dictionary id delta)
    (declared : (field, kind) ∈ baseDeclarations fields) (idEq : field.id = id) (fresh : seen.lookup id = none)
    (success : (readBaseBodyWith limits cursor entries size message id delta fun offset =>
      (Stream.Internal.readColumn limits input offset message (baseField kind)).map (TypedColumn.mk kind)) =
      .ok base) :
    BaseWire limits input fields seen cursor entries base := by
  cases delta with
  | true => contradiction
  | false =>
    simp only [readBaseBodyWith, Bool.false_eq_true, ite_false] at success
    split at success
    · contradiction
    rename_i entryBound
    split at success
    · contradiction
    rename_i workBound
    cases decoded : Stream.Internal.readColumn limits input (cursor.offset + 8 + size) message
        (baseField kind) with
    | error cause => simp [decoded, Except.map, Except.mapError, Bind.bind, Except.bind] at success
    | ok column =>
      simp [decoded, Except.map, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
      subst base
      exact ⟨⟨field, declared, idEq⟩, fresh, size, message, wire, tag,
        Stream.Internal.column_wire wf decoded, Nat.le_of_not_gt entryBound, rfl,
        Nat.le_of_not_gt workBound, rfl⟩

private theorem next_base_wire {limits : Stream.Limits} {input : KBytes} {fields : List MixedValueField}
    {seen : Bases} {missing entries : Nat} {cursor : Cursor}
    {base : BaseStep TypedColumn} (wf : input.wf = true)
    (success : nextBase limits input fields seen missing entries cursor = .ok base) :
    BaseWire limits input fields seen cursor entries base := by
  unfold nextBase nextBaseWith at success
  split at success
  · contradiction
  obtain ⟨result, read, success⟩ := bind_ok success
  cases result with
  | none => contradiction
  | some frame =>
    obtain ⟨size, message⟩ := frame
    cases tag : message.kind with
    | record => simp [tag, throw] at success
    | dictionary id delta =>
      simp only [tag] at success
      cases declared : (baseDeclarations fields).find? (fun field => field.1.id == id) with
      | none => simp [declared, throw] at success
      | some declaration =>
        obtain ⟨field, kind⟩ := declaration
        cases fresh : seen.lookup id with
        | some previous => simp [declared, fresh] at success
        | none =>
          simp only [declared, fresh, Option.isSome_none, Bool.false_eq_true, ite_false] at success
          exact base_body_wire wf (Stream.Internal.next_wire wf (mapError_ok read)) tag
            (List.mem_of_find?_eq_some declared) (beq_iff_eq.mp (List.find?_some (p := fun field : Dictionary.Field × Arrow.FieldType => field.1.id == id) declared)) fresh success

theorem bases_wire {limits : Stream.Limits} {input : KBytes} {fields : List MixedValueField}
    (wf : input.wf = true) (fuel entries : Nat) (cursor : Cursor) (seen : Bases) :
    BasesWire limits input fields fuel entries cursor seen
      (readBasesWith (nextBase limits input fields) fuel entries cursor seen) := by
  cases fuel with
  | zero => exact .complete
  | succ more =>
    rw [readBasesWith]
    cases next : nextBase limits input fields seen (more + 1) entries cursor with
    | error cause => exact .failed next
    | ok base =>
      exact .base (next_base_wire wf next)
        (bases_wire wf more base.entries base.next ((base.id, base.values) :: seen))
termination_by fuel

private theorem read_field_using_wire {bases : Bases} {α : Type} {bytes : α → KBytes} {position : Nat}
    {binding : Binding bases} {node : FieldNode} {descriptors : List α} {observed : ObservedColumn}
    (success : readFieldUsing bytes position node descriptors binding = .ok observed) :
    ColumnWireUsing bases bytes binding.field node descriptors observed := by
  cases binding with
  | plain field =>
    unfold readFieldUsing at success
    cases layout : Body.nextColumnUsing bytes field.type descriptors with
    | none => simp [layout, throw] at success
    | some pair =>
      obtain ⟨buffers, remaining⟩ := pair
      cases remaining with
      | cons => simp [layout, throw] at success
      | nil =>
        simp only [layout] at success
        obtain ⟨values, decoded, accepted⟩ := bind_ok success
        cases accepted
        exact ⟨buffers, layout, (Body.readColumn_iff ..).mp (mapError_ok decoded)⟩
  | dictionary field kind index cells found =>
    rcases descriptors with _ | ⟨bitmap, _ | ⟨data, _ | ⟨extra, rest⟩⟩⟩
    · contradiction
    · contradiction
    · unfold readFieldUsing at success
      obtain ⟨indices, decoded, success⟩ := bind_ok success
      obtain ⟨values, expanded, accepted⟩ := bind_ok success
      cases accepted
      have expanded := congrArg Except.toOption (mapError_ok expanded)
      rw [← Array.toArray_toList (xs := cells), Mixed.Signed.expand_reference] at expanded
      exact ⟨bitmap, data, cells.toList, rfl, found, Mixed.Signed.index_column_wire_with (mapError_ok decoded),
        rfl, expanded⟩
    · contradiction

theorem columns_using_wire {bases : Bases} {α : Type} {bytes : α → KBytes} {position : Nat}
    {bindings : List (Binding bases)} {nodes : List FieldNode} {descriptors : List α}
    {columns : Batch}
    (success : readColumnsUsing bytes position bindings nodes descriptors = .ok columns) :
    ColumnsWireUsing bases bytes (bindings.map Binding.field) nodes descriptors columns := by
  induction bindings generalizing position nodes descriptors columns with
  | nil => cases nodes <;> cases descriptors <;> cases success; exact .nil
  | cons binding bindings ih =>
    cases nodes with
    | nil => contradiction
    | cons node nodes =>
      obtain ⟨observed, decoded, success⟩ := bind_ok success
      obtain ⟨rest, accepted, exactColumns⟩ := bind_ok success
      cases exactColumns
      exact .cons (read_field_using_wire decoded) (ih accepted)


private theorem columns_wire {bases : Bases} {body : KBytes} {position : Nat}
    {bindings : List (Binding bases)} {nodes : List FieldNode} {descriptors : List Buffer}
    {columns : Batch}
    (success : readColumns body position bindings nodes descriptors = .ok columns) :
    ColumnsWire bases body (bindings.map Binding.field) nodes descriptors columns := by
  have wire := columns_using_wire success
  clear success
  generalize bindings.map Binding.field = fields at wire ⊢
  induction wire with
  | nil => exact .nil
  | cons column _ ih => exact .cons column ih

theorem read_columns_first_failure {bases : Bases} {body : KBytes} {position : Nat}
    {bindings : List (Binding bases)} {nodes : List FieldNode} {descriptors : List Buffer}
    {error : Error} (failed : readColumns body position bindings nodes descriptors = .error error) :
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
      change readColumnsUsing (Body.sliceBuffer body) position (binding :: bindings) (node :: nodes)
        descriptors = .error error at failed
      cases head : readFieldUsing (Body.sliceBuffer body) position node
          (descriptors.take (arity binding.field)) binding with
      | error cause =>
        simp [readColumnsUsing, head, Bind.bind, Except.bind] at failed
        cases failed
        exact .here head
      | ok observed =>
        cases tail : readColumnsUsing (Body.sliceBuffer body) (position + 1) bindings nodes (descriptors.drop (arity binding.field)) with
        | ok =>
          simp [readColumnsUsing, head, tail, Bind.bind, Except.bind, Pure.pure, Except.pure] at failed
        | error cause =>
          simp [readColumnsUsing, head, tail, Bind.bind, Except.bind] at failed
          cases failed
          exact .later (read_field_using_wire head) (ih tail)

theorem field_at_using {bases : Bases} {α : Type} {bytes : α → KBytes} {fields : List MixedValueField}
    {nodes : List FieldNode} {descriptors : List α} {batch : Batch}
    (wire : ColumnsWireUsing bases bytes fields nodes descriptors batch) {position : Nat}
    {field : MixedValueField} {node : FieldNode} {column : ObservedColumn}
    (fieldAt : fields[position]? = some field) (nodeAt : nodes[position]? = some node)
    (columnAt : batch[position]? = some column) :
    ColumnWireUsing bases bytes field node
      ((descriptors.drop (Mixed.Signed.bufferIndex (fields.map physical) position)).take (arity field)) column := by
  induction wire generalizing position with
  | nil => simp at fieldAt
  | cons wire tail ih =>
    cases position with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at fieldAt nodeAt columnAt
      subst field node column
      exact wire
    | succ position =>
      simp only [List.getElem?_cons_succ] at fieldAt nodeAt columnAt
      simpa only [List.map_cons, Mixed.Signed.bufferIndex, arity, List.drop_drop, Nat.add_comm] using
        ih fieldAt nodeAt columnAt

theorem field_at {bases : Bases} {body : KBytes} {fields : List MixedValueField}
    {nodes : List FieldNode} {descriptors : List Buffer} {batch : Batch}
    (wire : ColumnsWire bases body fields nodes descriptors batch) {position : Nat}
    {field : MixedValueField} {node : FieldNode} {column : ObservedColumn}
    (fieldAt : fields[position]? = some field) (nodeAt : nodes[position]? = some node)
    (columnAt : batch[position]? = some column) :
    ColumnWire bases body field node
      ((descriptors.drop (Mixed.Signed.bufferIndex (fields.map physical) position)).take (arity field)) column :=
  by
    have usingWire : ColumnsWireUsing bases (Body.sliceBuffer body) fields nodes descriptors batch := by
      clear fieldAt nodeAt columnAt
      induction wire with
      | nil => exact .nil
      | cons column _ ih => exact .cons column ih
    exact field_at_using usingWire fieldAt nodeAt columnAt

theorem decode_first_field_failure {limits : Stream.Limits} {input : KBytes} {start : Nat}
    {bases : Bases} {bindings : List (Binding bases)} {message : BatchMessage} {cause : Error}
    (fieldError : match cause with | .stream _ => False | _ => True)
    (failed : decodeRecord limits input start bindings message = .error cause) :
    ∃ body, readBody limits.ipc input start message.bodyLength = .ok body ∧
      message.metadata.Fits (bindings.map (Mixed.Signed.layoutField ∘ physical ∘ Binding.field)) body.len ∧
      FirstFieldFailure body 0 bindings message.metadata.nodes message.metadata.buffers cause := by
  unfold decodeRecord decodeRecordWith at failed
  cases opened : readBody limits.ipc input start message.bodyLength with
  | error error =>
    simp [opened, Except.mapError, Bind.bind, Except.bind] at failed
    subst cause
    exact False.elim fieldError
  | ok body =>
    simp [opened, Except.mapError, Bind.bind, Except.bind] at failed
    cases checked : validateBatch (bindings.map (Mixed.Signed.layoutField ∘ physical ∘ Binding.field))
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
    {bases : Bases} {bindings : List (Binding bases)} {message : BatchMessage} {batch : Batch}
    (success : decodeRecord limits input start bindings message = .ok batch) :
    ∃ body, readBody limits.ipc input start message.bodyLength = .ok body ∧
      message.metadata.Fits (bindings.map (Mixed.Signed.layoutField ∘ physical ∘ Binding.field)) body.len ∧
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
    {bases : Bases} {bindings : List (Binding bases)} {message : BatchMessage} {batch : Batch}
    (wf : input.wf = true)
    (success : decodeRecord limits input start bindings message = .ok batch) :
    RecordWire input start (bindings.map Binding.field) bases message batch := by
  obtain ⟨body, checked, fits, columns⟩ := decode_slice success
  have bytes := body_exact wf checked
  exact ⟨body, bytes.1, bytes.2, by simpa [List.map_map, Function.comp_def] using fits, columns⟩

private theorem next_record_wire {limits : Stream.Limits} {input : KBytes} {bases : Bases}
    {bindings : List (Binding bases)} {perRow fuel rows : Nat} {cursor : Cursor} {result : Option (RecordStep Batch)}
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

private theorem records_wire {limits : Stream.Limits} {input : KBytes} {bases : Bases}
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

private theorem after_bases_wire {limits : Many.Limits} {input : KBytes} {fields : List MixedValueField}
    {pass : BasePass TypedColumn} (wf : input.wf = true) :
    let result := afterBases limits input fields pass
    AfterBasesWire limits input fields pass result.1 result.2 := by
  dsimp only [afterBases, AfterBasesWire]
  cases pass.failure with
  | some cause => exact ⟨rfl, rfl⟩
  | none =>
    cases prepared : prepare fields pass.seen.reverse pass.cursor (limits.stream.entries - pass.entries) with
    | error cause => exact ⟨rfl, rfl⟩
    | ok pair => exact records_wire wf _ _ _ _

theorem read_wire {limits : Many.Limits} {input : KBytes} {trace : Trace}
    (success : Mixed.Values.read limits input = .ok trace) : TraceWire limits input trace := by
  unfold Mixed.Values.read at success
  obtain ⟨⟨fields, cursor⟩, opened, success⟩ := bind_ok success
  cases success
  obtain ⟨budget, wf, distinct, size, envelope, bytes, schema, work, rfl⟩ :=
    Mixed.Internal.open_schema_with_wire opened
  exact ⟨budget, wf, distinct, size, _, envelope, bytes, schema, work,
    bases_wire wf _ _ _ _, rfl, after_bases_wire wf⟩

private theorem member_wire {limits : Stream.Limits} {input : KBytes} {bases : Bases}
    {bindings : List (Binding bases)} {perRow fuel rows : Nat} {cursor : Cursor}
    {batches : List Batch} {stop : Mixed.Signed.Termination}
    (wire : RecordsWire limits input bindings perRow fuel rows cursor batches stop)
    {batch : Batch} (mem : batch ∈ batches) :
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

theorem batch_uses_schema {limits : Many.Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {batch : Batch} (mem : batch ∈ trace.batches) :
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

private theorem base_member_wire {limits : Stream.Limits} {input : KBytes}
    {fields : List MixedValueField} {fuel entries : Nat} {cursor : Cursor} {seen : Bases}
    {pass : BasePass TypedColumn} (wire : BasesWire limits input fields fuel entries cursor seen pass)
    {id : Int} {values : TypedColumn} (member : (id, values) ∈ pass.seen) (new : (id, values) ∉ seen) :
    ∃ field offset size message,
      (field, values.kind) ∈ baseDeclarations fields ∧ field.id = id ∧
      MessageWire limits input offset size message ∧ message.kind = .dictionary id false ∧
      Stream.ColumnWire input (offset + 8 + size) message (baseField values.kind) values.cells := by
  induction wire with
  | complete => exact False.elim (new member)
  | failed => exact False.elim (new member)
  | @base _ _ _ _ accepted _ original _ ih =>
    by_cases same : (id, values) = (accepted.id, accepted.values)
    · cases same
      obtain ⟨field, declared, idEq⟩ := original.declared
      obtain ⟨size, message, wire, tag, column, _⟩ := original.frame
      exact ⟨field, _, size, message, declared, idEq, wire, tag, column⟩
    · exact ih member (by simpa [same] using new)

theorem base_uses_schema {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {id : Int} {values : TypedColumn}
    (member : (id, values) ∈ trace.bases) :
    ∃ field offset size message,
      (field, values.kind) ∈ baseDeclarations trace.fields ∧ field.id = id ∧
      MessageWire (forWidth limits trace.fields.length) input offset size message ∧
      message.kind = .dictionary id false ∧
      Stream.ColumnWire input (offset + 8 + size) message (baseField values.kind) values.cells := by
  obtain ⟨_, pass, _, _, _, _, bases, exactBases, _⟩ := wire.schema
  exact base_member_wire bases (by simpa only [exactBases, List.mem_reverse] using member) (by simp)

theorem cells_typed_using {α : Type} (kind : Arrow.FieldType) (bytes : α → KBytes) (descriptors : List α)
    {buffers : Body.ColumnBuffers} (layout : Body.nextColumnUsing bytes kind descriptors = some (buffers, []))
    {rows : List Nat} {cells : Column} (wire : Body.CellsWire buffers rows cells)
    {cell : Option Value} (member : cell ∈ cells) : CellHasType kind cell := by
  induction rows generalizing cells with
  | nil => cases cells <;> simp_all [Body.CellsWire]
  | cons row rows ih =>
    cases cells with
    | nil => simp at member
    | cons head cells =>
      have ⟨atRow, rest⟩ := wire
      rcases List.mem_cons.mp member with eq | later
      · subst cell
        obtain ⟨valid, _, atRow⟩ := atRow
        cases kind <;> rcases descriptors with _ | ⟨bitmap, _ | ⟨data, _ | ⟨payload, rest⟩⟩⟩ <;>
          simp [Body.nextColumnUsing] at layout
        · obtain ⟨rfl, _⟩ := layout
          obtain ⟨word, _, rfl⟩ := atRow
          cases valid <;> trivial
        · obtain ⟨rfl, _⟩ := layout
          obtain ⟨lo, hi, _, _, _, _, atRow⟩ := atRow
          cases valid
          · simp at atRow
            subst head
            trivial
          · simp at atRow
            obtain ⟨text, _, rfl⟩ := atRow
            trivial
      · exact ih rest later

theorem base_column_typed {input : KBytes} {start : Nat} {message : BatchMessage}
    {kind : Arrow.FieldType} {cells : Column}
    (original : Stream.ColumnWire input start message (baseField kind) cells)
    {cell : Option Value} (selected : cell ∈ cells) : CellHasType kind cell := by
  obtain ⟨_, _, _, _, _, _, _, layout, column⟩ := original
  exact cells_typed_using kind _ _ layout column.2.2.1 selected

theorem base_cells_typed {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {id : Int} {values : TypedColumn}
    (member : (id, values) ∈ trace.bases) {cell : Option Value} (selected : cell ∈ values.cells) :
    CellHasType values.kind cell := by
  obtain ⟨_, _, _, _, _, _, _, _, original⟩ := base_uses_schema wire member
  exact base_column_typed original selected

theorem expanded_cell_typed {kind : Arrow.FieldType} {cells : Column}
    (typed : ∀ cell ∈ cells, CellHasType kind cell) {indices : Mixed.Signed.Indices}
    {values : Column} (expanded : Mixed.Signed.referenceExpand cells indices = some values)
    {cell : Option Value} (member : cell ∈ values) : CellHasType kind cell := by
  induction indices generalizing values with
  | nil =>
    cases expanded
    simp at member
  | cons index indices ih =>
    simp only [Mixed.Signed.referenceExpand, List.mapM_cons] at expanded
    cases head : Mixed.Signed.referenceCell cells index with
    | none => simp [head, Bind.bind, Option.bind] at expanded
    | some value =>
      cases tail : List.mapM (Mixed.Signed.referenceCell cells) indices with
      | none => simp [head, tail, Bind.bind, Option.bind] at expanded
      | some rest =>
        simp [head, tail, Bind.bind, Option.bind] at expanded
        subst values
        rcases List.mem_cons.mp member with eq | later
        · subst cell
          cases index with
          | none => cases head; trivial
          | some index =>
            by_cases negative : index < 0
            · simp [Mixed.Signed.referenceCell, negative] at head
            · exact typed _ (List.mem_of_getElem?
                (show cells[index.toNat]? = some value from by
                  simpa [Mixed.Signed.referenceCell, negative] using head))
        · exact ih tail later

theorem dictionary_cells_typed {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {body : KBytes} {field : Dictionary.Field}
    {kind : Arrow.FieldType} {index : DictionaryIndexType} {node : FieldNode} {descriptors : List Buffer}
    {indices : Mixed.Signed.Indices} {values : TypedColumn}
    (column : ColumnWire trace.bases body (.dictionary field kind index) node descriptors (.dictionary indices values))
    {cell : Option Value} (member : cell ∈ values.cells) :
    CellHasType kind cell := by
  obtain ⟨_, _, cells, _, lookup, _, _, expanded⟩ := column
  obtain ⟨before, after, locations, _⟩ := List.lookup_eq_some_iff.mp lookup
  have base : (field.id, TypedColumn.mk kind cells) ∈ trace.bases := by simp [locations]
  exact expanded_cell_typed (fun _ => base_cells_typed wire base) expanded member

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values
