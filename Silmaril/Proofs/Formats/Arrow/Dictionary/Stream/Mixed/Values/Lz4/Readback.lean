module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Defs
import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Thms
import Silmaril.Formats.Arrow.Layout.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4

open Silmaril.Formats
open Silmaril.Formats.Arrow (FieldNode Buffer Field Value)
open Silmaril.Formats.Arrow.Dictionary (BatchMessage DictionaryIndexType)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values (Bases Batch TypedColumn CellHasType rowWork ColumnWireUsing)
open Silmaril.Formats.Arrow.BodyCompression.Lz4Frame (Expanded)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Internal
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Internal (forWidth)

theorem expand_body_wire {limits : Limits} {ipc : Arrow.Limits} {input : KBytes}
    {fields : List Field} {state : State} {structural size : Nat} {message : BatchMessage}
    {logical : List Expanded} (wf : input.wf = true)
    (success : expandBody limits ipc input fields state structural size message = .ok logical) :
    BodyWire limits input fields state structural size message logical := by
  obtain ⟨body, length, _, original, layout, read, physical, preflight⟩ :=
    Arrow.Dictionary.Stream.Mixed.Values.Compressed.expand_body_using_wire wf success
  have decoded : Arrow.BodyCompression.Lz4Frame.readBody
      (bodyLimits limits state (workBeforeExpansion structural size message)) message.bodyLength body
        message.metadata.buffers = .ok logical := by
    cases result : Arrow.BodyCompression.Lz4Frame.readBody
      (bodyLimits limits state (workBeforeExpansion structural size message)) message.bodyLength body
        message.metadata.buffers <;> simp_all [Except.mapError]
  have wire := Arrow.BodyCompression.Lz4Frame.readBody_sound decoded
  have bound : expandedBytes logical ≤
      min state.expanded (state.cursor.work - workBeforeExpansion structural size message) :=
    wire.expandedBound
  change workBeforeExpansion structural size message ≤ state.cursor.work at preflight
  exact ⟨⟨body, length, original, layout, wire⟩, physical, by omega, by omega⟩

theorem decode_base_wire {kind : Arrow.FieldType} {nodes : List FieldNode}
    {logical : List Expanded} {column : TypedColumn}
    (success : decodeBase kind nodes logical = .ok column) :
    column.kind = kind ∧ BaseColumnWire kind nodes logical column.cells :=
  Arrow.Dictionary.Stream.Mixed.Values.Compressed.decode_base_wire success

private theorem expand_sound (limits : Limits) :
    Arrow.Dictionary.Stream.Mixed.Values.Compressed.ExpandSound (profile limits) (spec limits) := by
  intro ipc input fields state structural size message logical next wf success
  change expandStep limits ipc input fields state structural size message = .ok (logical, next) at success
  unfold expandStep at success
  cases decoded : expandBody limits ipc input fields state structural size message with
  | error cause => simp [decoded, Bind.bind, Except.bind] at success
  | ok buffers =>
    simp only [decoded, Bind.bind, Except.bind, Pure.pure] at success
    obtain ⟨rfl, rfl⟩ := success
    exact ⟨expand_body_wire wf decoded, rfl⟩

theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : read limits input = .ok trace) : TraceWire limits input trace := by
  unfold Arrow.Dictionary.Stream.Mixed.Values.Lz4.read at success
  cases parsed : Arrow.Dictionary.Stream.Mixed.Values.Compressed.read (profile limits) limits.typed
      (initial limits) input with
  | error cause => simp [parsed, Except.map] at success
  | ok trace' =>
    simp [parsed, Except.map] at success
    subst trace
    cases trace'
    exact Arrow.Dictionary.Stream.Mixed.Values.Compressed.read_wire (expand_sound limits) parsed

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

theorem base_uses_schema {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {id : Int} {values : TypedColumn}
    (member : (id, values) ∈ trace.bases) :
    ∃ seen entries state accepted,
      BaseWire limits (forWidth limits.typed trace.fields.length) input trace.fields seen entries state accepted ∧
      accepted.id = id ∧ accepted.values = values :=
  Arrow.Dictionary.Stream.Mixed.Values.Compressed.base_uses_schema wire member

theorem batch_uses_schema {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {batch : Batch} (member : batch ∈ trace.batches) :
    ∃ rows state accepted,
      RecordWire limits (forWidth limits.typed trace.fields.length) input trace.fields trace.bases
        (rowWork trace.fields) rows state accepted ∧ accepted.batch = batch :=
  Arrow.Dictionary.Stream.Mixed.Values.Compressed.batch_uses_schema wire member

theorem dictionary_cells_typed {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {field : Arrow.Dictionary.Field}
    {kind : Arrow.FieldType} {index : DictionaryIndexType} {node : FieldNode} {logical : List Expanded}
    {indices : Arrow.Dictionary.Stream.Mixed.Signed.Indices} {values : TypedColumn}
    (column : ColumnWireUsing trace.bases Expanded.bytes (.dictionary field kind index)
      node logical (.dictionary indices values)) {cell : Option Value} (member : cell ∈ values.cells) :
    CellHasType kind cell :=
  Arrow.Dictionary.Stream.Mixed.Values.Compressed.dictionary_cells_typed wire column member

open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed (referenceCell IndexCellWireWith)

theorem dictionary_slot {bases : Bases} {field : Arrow.Dictionary.Field} {kind : Arrow.FieldType}
    {index : DictionaryIndexType} {node : FieldNode} {logical : List Expanded}
    {indices : List (Option Int)} {values : TypedColumn}
    (column : ColumnWireUsing bases Expanded.bytes (.dictionary field kind index)
      node logical (.dictionary indices values)) {row : Nat} {slot : Option Int}
    (selected : indices[row]? = some slot) :
    ∃ bitmap data cells output, logical = [bitmap, data] ∧ bases.lookup field.id = some ⟨kind, cells⟩ ∧
      IndexCellWireWith index.signed index.width bitmap.bytes data.bytes row slot ∧
      values.cells[row]? = some output ∧ referenceCell cells slot = some output :=
  Arrow.Dictionary.Stream.Mixed.Values.Compressed.dictionary_slot column selected

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4
