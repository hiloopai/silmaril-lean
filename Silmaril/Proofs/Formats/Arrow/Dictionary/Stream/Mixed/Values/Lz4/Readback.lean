module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Defs
import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.Layout.Thms
import Silmaril.Prelude.Bytes.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4

open Silmaril.Formats
open Silmaril.Formats.Arrow (readBody body_exact readBody_iff validateBatch_iff EnvelopeWire FieldNode Buffer Field Value Column)
open Silmaril.Formats.Arrow.Dictionary (BatchMessage MixedValueField DictionaryIndexType readLz4BatchMessage)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values (Bases Batch TypedColumn CellHasType baseField
  baseDeclarations dictionaryFields rowWork ColumnWireUsing)
open Silmaril.Formats.Arrow.BodyCompression.Lz4Frame (Expanded)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Internal
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Internal (Binding)
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Internal (BasePass BaseStep Cursor baseFrameWork
  forWidth nextBaseWith nextRecordFrame readBasesWith recordFrameWork readBaseBodyWith)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Internal (RecordStep readRecordsUsing)

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

private theorem open_body_wire {ipc : Arrow.Limits} {input : KBytes} {fields : List Field}
    {start : Nat} {message : BatchMessage} {body : KBytes} (wf : input.wf = true)
    (success : openBody ipc input fields start message = .ok body) :
    body.len = message.bodyLength ∧
      body.toList = (input.toList.drop start).take message.bodyLength ∧
      message.metadata.Fits fields body.len := by
  unfold openBody at success
  obtain ⟨raw, bodyOk, success⟩ := bind_ok success
  obtain ⟨frame, checked, success⟩ := bind_ok success
  cases success
  exact ⟨(body_exact wf (mapError_ok bodyOk)).1, (body_exact wf (mapError_ok bodyOk)).2,
    (validateBatch_iff ..).mp ⟨frame, mapError_ok checked⟩⟩

theorem expand_body_wire {limits : Limits} {ipc : Arrow.Limits} {input : KBytes}
    {fields : List Field} {state : State} {structural size : Nat} {message : BatchMessage}
    {logical : List Expanded} (wf : input.wf = true)
    (success : expandBody limits ipc input fields state structural size message = .ok logical) :
    BodyWire limits input fields state structural size message logical := by
  unfold expandBody at success
  dsimp only at success
  split at success
  · contradiction
  rename_i physical
  split at success
  · contradiction
  rename_i preflight
  obtain ⟨body, bodyOk, success⟩ := bind_ok success
  obtain ⟨length, original, layout⟩ := open_body_wire wf bodyOk
  have wire := Arrow.BodyCompression.Lz4Frame.readBody_sound (mapError_ok success)
  have bytes : expandedBytes logical ≤
      min state.expanded (state.cursor.work - workBeforeExpansion structural size message) :=
    wire.expandedBound
  exact ⟨⟨body, length, original, layout, wire⟩, by omega, by omega, by omega⟩

theorem decode_base_wire {kind : Arrow.FieldType} {nodes : List FieldNode}
    {logical : List Expanded} {column : TypedColumn}
    (success : decodeBase kind nodes logical = .ok column) :
    column.kind = kind ∧ BaseColumnWire kind nodes logical column.cells := by
  cases decoded : Arrow.Dictionary.Stream.Internal.readColumnUsing Expanded.bytes kind nodes logical with
  | error cause => simp [decodeBase, decoded, Except.map, Except.mapError] at success
  | ok cells =>
    simp [decodeBase, decoded, Except.map, Except.mapError] at success
    subst column
    exact ⟨rfl, Arrow.Dictionary.Stream.Internal.column_using_wire decoded⟩

private theorem admitted_base {limits : Arrow.Dictionary.Stream.Limits} {cursor : Cursor}
    {entries size : Nat} {message : BatchMessage} {id : Int} {delta : Bool}
    {admitted : BaseStep Unit}
    (success : readBaseBodyWith limits cursor entries size message id delta (fun _ => .ok ()) = .ok admitted) :
    delta = false ∧ message.metadata.rowCount ≤ entries ∧ admitted.entries = entries - message.metadata.rowCount := by
  cases delta
  · simp only [readBaseBodyWith, Bool.false_eq_true, ite_false] at success
    split at success
    · contradiction
    rename_i count
    split at success
    · contradiction
    cases success
    exact ⟨rfl, Nat.le_of_not_gt count, rfl⟩
  · contradiction

private theorem read_base_wire {limits : Limits} {frameLimits : Arrow.Dictionary.Stream.Limits} {input : KBytes}
    {fields : List MixedValueField} {seen : Bases} {entries size : Nat} {state : State}
    {message : BatchMessage} {id : Int} {delta : Bool} {field : Arrow.Dictionary.Field}
    {kind : Arrow.FieldType} {accepted : BaseStep TypedColumn State} (wf : input.wf = true)
    (wire : MessageWire frameLimits input state.cursor.offset size message)
    (tag : message.kind = .dictionary id delta)
    (declared : (field, kind) ∈ baseDeclarations fields) (idEq : field.id = id)
    (fresh : seen.lookup id = none)
    (success : readBase limits frameLimits input state entries kind size message id delta = .ok accepted) :
    BaseWire limits frameLimits input fields seen entries state accepted := by
  unfold readBase at success
  obtain ⟨admitted, admittedOk, success⟩ := bind_ok
    (x := (readBaseBodyWith frameLimits state.cursor entries size message id delta (fun _ => .ok ())).mapError
      (Error.typed ∘ Arrow.Dictionary.Stream.Mixed.Signed.Error.stream)) success
  obtain ⟨deltaEq, bound, entriesEq⟩ := admitted_base (mapError_ok admittedOk)
  dsimp only at success
  obtain ⟨logical, logicalOk, success⟩ := bind_ok
    (x := expandBody limits frameLimits.ipc input [baseField kind] state
      (baseFrameWork frameLimits.ipc.fields + message.metadata.rowCount) size message) success
  obtain ⟨values, decoded, success⟩ := bind_ok
    (x := decodeBase kind message.metadata.nodes logical) success
  cases success
  obtain ⟨kindEq, column⟩ := decode_base_wire decoded
  refine ⟨⟨field, kindEq.symm ▸ declared, idEq⟩, fresh, size, message, logical, wire, deltaEq ▸ tag,
    ?_, ?_, bound, entriesEq, rfl⟩
  · simpa only [kindEq] using expand_body_wire wf logicalOk
  · simpa only [kindEq] using column

private theorem next_base_wire {limits : Limits} {frameLimits : Arrow.Dictionary.Stream.Limits} {input : KBytes}
    {fields : List MixedValueField} {seen : Bases} {missing entries : Nat} {state : State}
    {accepted : BaseStep TypedColumn State} (wf : input.wf = true)
    (success : nextBase limits frameLimits input fields seen missing entries state = .ok accepted) :
    BaseWire limits frameLimits input fields seen entries state accepted := by
  unfold nextBase at success
  cases selected : selectBase limits frameLimits input fields seen missing entries state with
  | error cause => simp [selected] at success
  | ok result =>
    simp only [selected] at success
    unfold selectBase nextBaseWith at selected
    split at selected
    · contradiction
    obtain ⟨frame, opened, selected⟩ := bind_ok selected
    cases frame with
    | none => contradiction
    | some pair =>
      obtain ⟨size, message⟩ := pair
      cases tag : message.kind with
      | record => simp [tag, throw] at selected
      | dictionary id delta =>
        simp only [tag] at selected
        cases found : (baseDeclarations fields).find? (fun field => field.1.id == id) with
        | none => simp [found, throw] at selected
        | some declaration =>
          obtain ⟨field, kind⟩ := declaration
          cases fresh : seen.lookup id with
          | some previous => simp [found, fresh] at selected
          | none =>
            simp only [found, fresh, Option.isSome_none, Bool.false_eq_true, ite_false, Except.ok.injEq] at selected
            rw [← selected] at success
            exact read_base_wire wf (Arrow.Dictionary.Stream.Internal.next_using_wire wf (mapError_ok opened))
              tag (List.mem_of_find?_eq_some found) (beq_iff_eq.mp (List.find?_some
                (p := fun field : Arrow.Dictionary.Field × Arrow.FieldType => field.1.id == id) found)) fresh success

private theorem bases_wire {limits : Limits} {frameLimits : Arrow.Dictionary.Stream.Limits} {input : KBytes}
    {fields : List MixedValueField} (wf : input.wf = true) (fuel entries : Nat) (state : State) (seen : Bases) :
    BasesWire limits frameLimits input fields fuel entries state seen
      (readBasesWith (nextBase limits frameLimits input fields) fuel entries state seen) := by
  induction fuel generalizing entries state seen with
  | zero => exact .complete
  | succ fuel ih =>
    rw [readBasesWith]
    cases step : nextBase limits frameLimits input fields seen (fuel + 1) entries state with
    | error cause => exact .failed step
    | ok accepted => exact .base (next_base_wire wf step) (ih _ _ _)

private theorem next_record_wire {limits : Limits} {frameLimits : Arrow.Dictionary.Stream.Limits} {input : KBytes}
    {bases : Bases} {bindings : List (Binding bases)} {perRow fuel rows : Nat}
    {state : State} {result : Option (RecordStep Batch State)} (wf : input.wf = true)
    (success : nextRecord limits frameLimits input bindings perRow fuel rows state = .ok result) :
    match result with
    | none => EnvelopeWire frameLimits.ipc input.toList state.cursor.offset .eos
    | some accepted =>
      fuel ≠ 0 ∧ RecordWire limits frameLimits input (bindings.map Binding.field) bases perRow rows state accepted := by
  unfold nextRecord at success
  cases opened : nextRecordFrame frameLimits input bases fuel state.cursor (openFrame frameLimits input) with
  | error cause => simp [opened] at success
  | ok frame =>
    have wire := Arrow.Dictionary.Stream.Many.Internal.next_record_frame_using_wire wf opened
    cases frame with
    | none =>
      simp only [opened] at success
      cases success
      exact wire
    | some pair =>
      obtain ⟨size, message⟩ := pair
      obtain ⟨hasFuel, original, tag⟩ := wire
      simp only [opened] at success
      cases decoded : readRecord limits frameLimits input bindings perRow rows state size message with
      | error cause => simp [decoded, Except.map] at success
      | ok accepted =>
        simp only [decoded, Except.map, Except.ok.injEq] at success
        subst result
        unfold readRecord at decoded
        dsimp only at decoded
        split at decoded
        · contradiction
        rename_i rowLimit
        obtain ⟨logical, logicalOk, decoded⟩ := bind_ok decoded
        obtain ⟨batch, columns, decoded⟩ := bind_ok decoded
        cases decoded
        exact ⟨hasFuel, size, message, logical, original, tag, expand_body_wire wf logicalOk,
          Arrow.Dictionary.Stream.Mixed.Values.Internal.columns_using_wire (mapError_ok columns),
          Nat.le_of_not_gt rowLimit, rfl, rfl⟩

private theorem records_wire {limits : Limits} {frameLimits : Arrow.Dictionary.Stream.Limits} {input : KBytes}
    {bases : Bases} {bindings : List (Binding bases)} (wf : input.wf = true) (perRow fuel rows : Nat)
    (state : State) :
    let result := readRecordsUsing fail (finish input) (.typed (.stream (.frame .batchLimit)))
      (nextRecord limits frameLimits input bindings perRow) fuel rows state
    RecordsWire limits frameLimits input bindings perRow fuel rows state result.1 result.2 := by
  dsimp only
  rw [readRecordsUsing]
  cases next : nextRecord limits frameLimits input bindings perRow fuel rows state with
  | error cause => exact .failed next
  | ok result =>
    have original := next_record_wire wf next
    cases result with
    | none => exact .marker original
    | some accepted =>
      cases fuel with
      | zero => exact False.elim (original.1 rfl)
      | succ more => exact .record original.2 (records_wire wf perRow more accepted.rows accepted.next)
termination_by fuel

private theorem after_bases_wire {limits : Limits} {input : KBytes} {fields : List MixedValueField}
    (pass : BasePass TypedColumn State Error) (wf : input.wf = true) :
    let result := afterBases limits input fields pass
    AfterBasesWire limits input fields pass result.1 result.2 := by
  unfold AfterBasesWire afterBases
  cases stopped : pass.failure with
  | some cause => exact ⟨rfl, rfl⟩
  | none =>
    cases bound : Arrow.Dictionary.Stream.Mixed.Values.Internal.prepare fields pass.seen.reverse pass.cursor.cursor
        (limits.typed.stream.entries - pass.entries) with
    | error cause => exact ⟨rfl, rfl⟩
    | ok bindings => exact records_wire wf (rowWork fields) _ _ _

theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : read limits input = .ok trace) : TraceWire limits input trace := by
  unfold Arrow.Dictionary.Stream.Mixed.Values.Lz4.read at success
  obtain ⟨opening, opened, success⟩ := bind_ok success
  obtain ⟨fields, cursor⟩ := opening
  obtain ⟨bound, wf, distinct, size, envelope, exactSchema, schema, work, rfl⟩ :=
    Arrow.Dictionary.Stream.Mixed.Internal.open_schema_with_wire opened
  cases success
  exact ⟨bound, wf, distinct, size, _, envelope, exactSchema, schema, work,
    bases_wire wf _ _ _ _, rfl, after_bases_wire _ wf⟩

theorem buffer_at {limits : Limits} {input : KBytes} {fields : List Field} {state : State}
    {structural size : Nat} {message : BatchMessage} {logical : List Expanded}
    (wire : BodyWire limits input fields state structural size message logical)
    {ordinal : Nat} {descriptor : Buffer} (selected : message.metadata.buffers[ordinal]? = some descriptor) :
    ∃ body buffer, logical[ordinal]? = some buffer ∧ buffer.plan.wire = descriptor ∧
      Arrow.BodyCompression.Lz4Frame.BufferWire
        (bodyLimits limits state (workBeforeExpansion structural size message)) body buffer ∧
      (body.slice descriptor.offset descriptor.length).toList =
        (input.toList.drop (state.cursor.offset + 8 + size + descriptor.offset)).take descriptor.length := by
  obtain ⟨body, len, bytes, _, decoded⟩ := wire.original
  obtain ⟨buffer, atBuffer, desc, exact, _, span⟩ := decoded.buffer_at selected
  have extent := (Arrow.BuffersFit.mem_fits decoded.layout (List.mem_of_getElem? selected)).2.2
  have remains : descriptor.length ≤ message.bodyLength - descriptor.offset := by omega
  refine ⟨body, buffer, atBuffer, desc, exact, span.trans ?_⟩
  rw [bytes, List.drop_take, List.take_take, Nat.min_eq_left remains, List.drop_drop]

private theorem base_member {limits : Limits} {frameLimits : Arrow.Dictionary.Stream.Limits}
    {input : KBytes} {fields : List MixedValueField} {fuel entries : Nat} {state : State}
    {seen : Bases} {pass : BasePass TypedColumn State Error}
    (wire : BasesWire limits frameLimits input fields fuel entries state seen pass)
    {id : Int} {values : TypedColumn} (member : (id, values) ∈ pass.seen) (new : (id, values) ∉ seen) :
    ∃ prior remaining start accepted,
      BaseWire limits frameLimits input fields prior remaining start accepted ∧
      accepted.id = id ∧ accepted.values = values := by
  induction wire with
  | complete => exact False.elim (new member)
  | failed => exact False.elim (new member)
  | @base _ entries state seen accepted pass here _ ih =>
    by_cases hereId : (id, values) = (accepted.id, accepted.values)
    · exact ⟨seen, entries, state, accepted, here, (congrArg Prod.fst hereId).symm, (congrArg Prod.snd hereId).symm⟩
    · exact ih member (by simp [hereId, new])

theorem base_uses_schema {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {id : Int} {values : TypedColumn}
    (member : (id, values) ∈ trace.bases) :
    ∃ seen entries state accepted,
      BaseWire limits (forWidth limits.typed trace.fields.length) input trace.fields seen entries state accepted ∧
      accepted.id = id ∧ accepted.values = values := by
  obtain ⟨_, pass, _, _, _, _, bases, exactBases, _⟩ := wire.schema
  exact base_member bases (by simpa only [exactBases, List.mem_reverse] using member) (by simp)

private theorem record_member {limits : Limits} {frameLimits : Arrow.Dictionary.Stream.Limits}
    {input : KBytes} {bases : Bases} {bindings : List (Binding bases)} {perRow fuel rows : Nat}
    {state : State} {batches : List Batch} {stop : Termination}
    (wire : RecordsWire limits frameLimits input bindings perRow fuel rows state batches stop)
    {batch : Batch} (member : batch ∈ batches) :
    ∃ remaining start accepted,
      RecordWire limits frameLimits input (bindings.map Binding.field) bases perRow remaining start accepted ∧
      accepted.batch = batch := by
  induction wire with
  | failed => simp at member
  | marker => simp at member
  | record here _ ih =>
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨_, _, _, here, rfl⟩
    · exact ih rest

theorem batch_uses_schema {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {batch : Batch} (member : batch ∈ trace.batches) :
    ∃ rows state accepted,
      RecordWire limits (forWidth limits.typed trace.fields.length) input trace.fields trace.bases
        (rowWork trace.fields) rows state accepted ∧ accepted.batch = batch := by
  obtain ⟨_, pass, _, _, _, _, _, bases, finished⟩ := wire.schema
  unfold AfterBasesWire at finished
  cases failed : pass.failure with
  | some cause =>
    rw [failed] at finished
    simp [finished.1] at member
  | none =>
    rw [failed] at finished
    cases prepared : Arrow.Dictionary.Stream.Mixed.Values.Internal.prepare trace.fields pass.seen.reverse
        pass.cursor.cursor (limits.typed.stream.entries - pass.entries) with
    | error cause =>
      rw [prepared] at finished
      simp [finished.1] at member
    | ok bound =>
      rw [prepared] at finished
      obtain ⟨rows, state, accepted, original, exactBatch⟩ := record_member finished member
      exact ⟨rows, state, accepted, by simpa only [bound.1.property, bases] using original, exactBatch⟩

theorem dictionary_cells_typed {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {field : Arrow.Dictionary.Field}
    {kind : Arrow.FieldType} {index : DictionaryIndexType} {node : FieldNode} {logical : List Expanded}
    {indices : Arrow.Dictionary.Stream.Mixed.Signed.Indices} {values : TypedColumn}
    (column : ColumnWireUsing trace.bases Expanded.bytes (.dictionary field kind index)
      node logical (.dictionary indices values)) {cell : Option Value} (member : cell ∈ values.cells) :
    CellHasType kind cell := by
  obtain ⟨_, _, cells, _, lookup, _, _, expanded⟩ := column
  obtain ⟨before, after, locations, _⟩ := List.lookup_eq_some_iff.mp lookup
  have base : (field.id, TypedColumn.mk kind cells) ∈ trace.bases := by simp [locations]
  obtain ⟨_, _, _, accepted, original, _, same⟩ := base_uses_schema wire base
  obtain ⟨_, message, buffers, _, _, _, source, _⟩ := original.frame
  rw [same] at source
  obtain ⟨node, typedBuffers, _, layout, typed⟩ := source
  exact Arrow.Dictionary.Stream.Mixed.Values.expanded_cell_typed
    (fun _ selected => Arrow.Dictionary.Stream.Mixed.Values.cells_typed_using kind Expanded.bytes buffers
      layout typed selected) expanded member

open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed (referenceCell referenceExpand IndexCellWireWith)

private theorem reference_at {cells values : Column} {indices : List (Option Int)}
    (expanded : referenceExpand cells indices = some values) {row : Nat} {index : Option Int}
    (selected : indices[row]? = some index) :
    ∃ output, values[row]? = some output ∧ referenceCell cells index = some output := by
  induction indices generalizing row values with
  | nil => simp at selected
  | cons indexHead rest ih =>
    simp only [referenceExpand, List.mapM_cons] at expanded
    cases first : referenceCell cells indexHead with
    | none => simp [first, Bind.bind, Option.bind] at expanded
    | some output =>
      cases tail : List.mapM (referenceCell cells) rest with
      | none => simp [first, tail, Bind.bind, Option.bind] at expanded
      | some outputs =>
        simp [first, tail, Bind.bind, Option.bind] at expanded
        subst values
        cases row with
        | zero =>
          have same : indexHead = index := by simpa using selected
          exact ⟨output, rfl, same ▸ first⟩
        | succ row => exact ih tail selected

theorem dictionary_slot {bases : Bases} {field : Arrow.Dictionary.Field} {kind : Arrow.FieldType}
    {index : DictionaryIndexType} {node : FieldNode} {logical : List Expanded}
    {indices : List (Option Int)} {values : TypedColumn}
    (column : ColumnWireUsing bases Expanded.bytes (.dictionary field kind index)
      node logical (.dictionary indices values)) {row : Nat} {slot : Option Int}
    (selected : indices[row]? = some slot) :
    ∃ bitmap data cells output, logical = [bitmap, data] ∧ bases.lookup field.id = some ⟨kind, cells⟩ ∧
      IndexCellWireWith index.signed index.width bitmap.bytes data.bytes row slot ∧
      values.cells[row]? = some output ∧ referenceCell cells slot = some output := by
  obtain ⟨bitmap, data, cells, shape, lookup, slots, _, expanded⟩ := column
  obtain ⟨output, valueAt, expandedAt⟩ := reference_at expanded selected
  exact ⟨bitmap, data, cells, output, shape, lookup, slots.cell_at selected, valueAt, expandedAt⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4
