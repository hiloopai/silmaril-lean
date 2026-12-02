module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Thms
import Silmaril.Formats.Arrow.Framing.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed

open Silmaril.Formats
open Arrow (Column FieldNode Value)
open Arrow.Dictionary (DictionaryIndexType MixedValueField)
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Internal
open Silmaril.Formats.Arrow.Dictionary.File.Many (narrow)
open Arrow.Dictionary.Stream.Mixed.Values (Bases Batch TypedColumn ObservedColumn
  arity bufferIndex CellHasType ColumnWireUsing)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed (Indices IndexCellWireWith referenceCell)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Internal (layoutFields)

variable {α β ε : Type} {profile : Profile α β ε} {bodyWire : BodyRelation α β}

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

theorem schema_exactUsing {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes} (index : Opened profile limits input) :
    ∃ size, Arrow.readEnvelope limits.file.ipc input 8 = .ok (.metadata size) ∧
      (input.slice 16 size).toList = (input.toList.drop 16).take size ∧
      profile.schema limits.file.ipc (input.slice 16 size) =
        .ok (index.footer.compressedBody, index.footer.fields) := by
  have checked := index.layout.schemaRead
  unfold Arrow.Dictionary.File.Internal.checkSchemaWith at checked
  cases opened : Arrow.readEnvelope limits.file.ipc input 8 with
  | error cause => simp [opened, Except.mapError, Bind.bind, Except.bind] at checked
  | ok envelope =>
    cases envelope with
    | eos => simp [opened, Except.mapError, Bind.bind, Except.bind, throw] at checked
    | metadata size =>
      by_cases truncated : 16 + size + 8 > index.span.start
      · simp [opened, Except.mapError, Bind.bind, Except.bind, truncated, throw] at checked
      cases parsed : profile.schema limits.file.ipc (input.slice 16 size) with
      | error cause =>
        simp [opened, readSchema, parsed, Except.mapError, Bind.bind, Except.bind, truncated] at checked
      | ok schema =>
        obtain ⟨feature, fields⟩ := schema
        by_cases featureEq : feature = index.footer.compressedBody
        · by_cases fieldsEq : fields = index.footer.fields
          · exact ⟨size, rfl, Arrow.metadata_exact index.span.source opened,
              by simpa [featureEq, fieldsEq] using parsed⟩
          · simp [opened, readSchema, parsed, Except.mapError, Bind.bind, Except.bind, truncated, featureEq,
              fieldsEq, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at checked
        · simp [opened, readSchema, parsed, Except.mapError, Bind.bind, Except.bind, truncated, featureEq,
            throw, throwThe, MonadExceptOf.throw] at checked

theorem dictionary_wire {input : KBytes} {ipc : Arrow.Limits} {kind : Arrow.FieldType}
    {descriptor : Arrow.FileBlock} {message : Arrow.Dictionary.BatchMessage} {allowance : α}
    {values : TypedColumn} (sound : ExpandSound profile bodyWire) (source : input.wf = true)
    (read : readDictionary profile ipc input kind descriptor message allowance = .ok values) :
    values.kind = kind ∧ ∃ logical,
      bodyWire input [Arrow.Dictionary.Stream.Mixed.Values.baseField kind] descriptor message allowance logical ∧
      Arrow.Dictionary.Stream.Mixed.Values.Compressed.BaseColumnWire profile.bytes kind message.metadata.nodes
        logical values.cells := by
  unfold readDictionary at read
  obtain ⟨logical, expanded, typed⟩ := bind_ok read
  have ⟨kind, body⟩ := Arrow.Dictionary.Stream.Mixed.Values.Compressed.decode_base_wire typed
  exact ⟨kind, logical, sound source expanded, body⟩

private theorem read_base_wire {frameLimits : Arrow.Dictionary.File.Limits}
    {input : KBytes} {kinds : List (Int × Arrow.FieldType)}
    {base : PlannedBase profile.parse α kinds frameLimits input} {values : TypedColumn}
    (sound : ExpandSound profile bodyWire) (source : input.wf = true)
    (read : readBase profile base = .ok values) : BaseWire profile bodyWire base values := by
  obtain ⟨kind, body⟩ := dictionary_wire sound source read
  exact ⟨kind, body⟩

private theorem decoded_lookup {frameLimits : Arrow.Dictionary.File.Limits}
    {input : KBytes} {kinds : List (Int × Arrow.FieldType)}
    {plans : List (PlannedBase profile.parse α kinds frameLimits input)} {bases : Bases} {id : Int} {values : TypedColumn}
    (sound : ExpandSound profile bodyWire) (decoded : BasesDecoded profile plans bases) (source : input.wf = true) (found : bases.lookup id = some values) :
    ∃ (n : Nat) (base : PlannedBase profile.parse α kinds frameLimits input), plans[n]? = some base ∧ base.original.id = id ∧ BaseWire profile bodyWire base values := by
  induction decoded with
  | nil => contradiction
  | @cons base rest column tail read _ ih =>
    by_cases key : id = base.original.id
    · subst id
      have exactValue : column = values := by simpa [List.lookup_cons] using found
      subst values
      exact ⟨0, base, rfl, rfl, read_base_wire sound source read⟩
    · have different : (id == base.original.id) = false := beq_eq_false_iff_ne.mpr key
      obtain ⟨n, original, selected, exactId, wire⟩ :=
        ih (by simpa [List.lookup_cons, different] using found)
      exact ⟨n + 1, original, selected, exactId, wire⟩

theorem base_exact {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes}
    (sound : ExpandSound profile bodyWire) (index : Index profile limits input)
    {id : Int} {values : TypedColumn} (found : index.bases.lookup id = some values) :
    ∃ (n : Nat) (base : PlannedBase profile.parse α
        (Arrow.Dictionary.File.Mixed.Values.Internal.declarations index.footer.fields)
        (narrow limits index.footer.fields.length) input),
      index.basePlans[n]? = some base ∧ index.footer.dictionaries[n]? = some base.original.descriptor ∧
      (Arrow.Dictionary.File.Mixed.Values.Internal.declarations index.footer.fields).lookup id = some values.kind ∧
      base.original.block.message.kind = .dictionary id false ∧ BaseWire profile bodyWire base values := by
  obtain ⟨n, base, selected, exactId, wire⟩ := decoded_lookup sound index.decoded index.span.source found
  refine ⟨n, base, selected, ?_, ?_, exactId ▸ base.original.kind, wire⟩
  · rw [← index.baseOrder, List.getElem?_map, selected]
    rfl
  · rw [← exactId, wire.kind]
    exact base.declared

private theorem descriptor_at {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes} {footer : Arrow.Dictionary.Lz4MixedValueFileFooter} {bases : Bases}
    (index : RecordIndex profile limits input footer bases)
    {n : Nat} {record : PlannedRecord profile.parse α ε (narrow limits footer.fields.length) input}
    (selected : index.records[n]? = some record) : footer.records[n]? = some record.original.descriptor := by
  rw [← index.recordOrder, List.getElem?_map, selected]
  rfl

private theorem read_record_wire {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes}
    (sound : ExpandSound profile bodyWire) {footer : Arrow.Dictionary.Lz4MixedValueFileFooter} {bases : Bases}
    (index : RecordIndex profile limits input footer bases)
    {record : PlannedRecord profile.parse α ε (narrow limits footer.fields.length) input} {batch : Batch}
    (read : index.readRecord record = .ok batch) : RecordIndex.Wire bodyWire index record batch := by
  unfold RecordIndex.readRecord at read
  have read := mapError_ok read
  unfold decodeRecordUsing at read
  dsimp only at read
  obtain ⟨allowance, admitted, read⟩ := bind_ok read
  obtain ⟨logical, expanded, typed⟩ := bind_ok read
  have columns := Arrow.Dictionary.Stream.Mixed.Values.Internal.columns_using_wire (mapError_ok typed)
  rw [index.bindings.property] at columns
  exact ⟨allowance, logical, admitted,
    sound index.source expanded,
    columns⟩

theorem readBatchAt_exactUsing {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes}
    (sound : ExpandSound profile bodyWire) {footer : Arrow.Dictionary.Lz4MixedValueFileFooter} {bases : Bases}
    (index : RecordIndex profile limits input footer bases)
    {n : Nat} {batch : Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.records[n]? = some record ∧ footer.records[n]? = some record.original.descriptor ∧
      RecordIndex.Wire bodyWire index record batch := by
  unfold RecordIndex.readBatchAt at read
  cases selected : index.records[n]? with
  | none => simp [selected, Option.mapM, Pure.pure, Except.pure] at read
  | some record =>
    cases decoded : index.readRecord record with
    | error cause => simp [selected, decoded, Option.mapM, Functor.map, Except.map] at read
    | ok value =>
      have same : value = batch := by
        simpa [selected, decoded, Option.mapM, Functor.map, Except.map] using read
      subst value
      exact ⟨record, rfl, descriptor_at index selected, read_record_wire sound index decoded⟩

theorem readBatchAt_fieldUsing {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes}
    (sound : ExpandSound profile bodyWire) (layout_sound : NodeCountSound bodyWire)
    {footer : Arrow.Dictionary.Lz4MixedValueFileFooter} {bases : Bases}
    (index : RecordIndex profile limits input footer bases)
    {n position : Nat} {batch : Batch} {field : MixedValueField} {column : ObservedColumn}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : footer.fields[position]? = some field) (columnAt : batch[position]? = some column) :
    ∃ (record : PlannedRecord profile.parse α ε (narrow limits footer.fields.length) input)
      (allowance : α) (logical : List β) (node : FieldNode),
      footer.records[n]? = some record.original.descriptor ∧
      bodyWire input (layoutFields footer.fields) record.original.descriptor record.original.block.message
        allowance logical ∧ record.original.block.message.metadata.nodes[position]? = some node ∧
      ColumnWireUsing bases profile.bytes field node
        ((logical.drop (bufferIndex footer.fields position)).take (arity field)) column := by
  obtain ⟨record, _, atFooter, checked⟩ := readBatchAt_exactUsing sound index read
  obtain ⟨allowance, logical, _, wire, columns⟩ := checked
  have nodeCount := layout_sound wire
  have fieldBound := List.getElem?_eq_some_iff.mp fieldAt |>.1
  have bound : position < record.original.block.message.metadata.nodes.length := by
    rw [nodeCount]
    simpa only [layoutFields, List.length_map] using fieldBound
  have nodeAt := List.getElem?_eq_getElem bound
  exact ⟨record, allowance, logical, _, atFooter, wire, nodeAt, columns.field_at fieldAt nodeAt columnAt⟩

theorem readBatchAt_slotUsing {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes}
    (sound : ExpandSound profile bodyWire) (layout_sound : NodeCountSound bodyWire)
    {footer : Arrow.Dictionary.Lz4MixedValueFileFooter} {bases : Bases}
    (index : RecordIndex profile limits input footer bases)
    {n position row : Nat} {batch : Batch} {field : Arrow.Dictionary.Field} {kind : Arrow.FieldType}
    {indexType : DictionaryIndexType} {indices : Indices} {values : TypedColumn} {slot : Option Int}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : footer.fields[position]? = some (.dictionary field kind indexType))
    (columnAt : batch[position]? = some (.dictionary indices values)) (selected : indices[row]? = some slot) :
    ∃ (record : PlannedRecord profile.parse α ε (narrow limits footer.fields.length) input)
      (allowance : α) (logical : List β) (bitmap data : β)
      (cells : Column) (output : Option Value),
      footer.records[n]? = some record.original.descriptor ∧
      bodyWire input (layoutFields footer.fields) record.original.descriptor record.original.block.message
        allowance logical ∧
      (logical.drop (bufferIndex footer.fields position)).take 2 = [bitmap, data] ∧
      bases.lookup field.id = some ⟨kind, cells⟩ ∧
      IndexCellWireWith indexType.signed indexType.width (profile.bytes bitmap) (profile.bytes data) row slot ∧
      values.cells[row]? = some output ∧ referenceCell cells slot = some output := by
  obtain ⟨record, allowance, logical, _, descriptor, body, _, column⟩ :=
    readBatchAt_fieldUsing sound layout_sound index read fieldAt columnAt
  obtain ⟨bitmap, data, cells, output, layout, lookup, indexWire, valueAt, expansion⟩ :=
    Arrow.Dictionary.Stream.Mixed.Values.Compressed.dictionary_slot column selected
  exact ⟨record, allowance, logical, bitmap, data, cells, output, descriptor, body, layout, lookup,
    indexWire, valueAt, expansion⟩

theorem dictionary_cells_typed {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes}
    (sound : ExpandSound profile bodyWire) (layout_sound : NodeCountSound bodyWire)
    (index : Index profile limits input)
    {n position : Nat} {batch : Batch} {field : Arrow.Dictionary.Field} {kind : Arrow.FieldType}
    {indexType : DictionaryIndexType} {indices : Indices} {values : TypedColumn}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some (.dictionary field kind indexType))
    (columnAt : batch[position]? = some (.dictionary indices values))
    {cell : Option Value} (member : cell ∈ values.cells) : CellHasType kind cell := by
  obtain ⟨_, _, _, _, _, _, _, column⟩ :=
    readBatchAt_fieldUsing sound layout_sound index.recordIndex read fieldAt columnAt
  obtain ⟨_, _, cells, _, lookup, _, _, expanded⟩ := column
  obtain ⟨_, base, _, _, _, _, original⟩ := base_exact sound index lookup
  obtain ⟨logical, _, _, _, _, layout, cellsWire⟩ := original.body
  apply Arrow.Dictionary.Stream.Mixed.Values.expanded_cell_typed _ expanded member
  intro baseCell baseMember
  have typed := Arrow.Dictionary.Stream.Mixed.Values.cells_typed_using base.kind profile.bytes logical layout cellsWire
    baseMember
  have kindEq : kind = base.kind := original.kind
  exact kindEq.symm ▸ typed

private theorem record_failure_offset {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes} {footer : Arrow.Dictionary.Lz4MixedValueFileFooter} {bases : Bases}
    (index : RecordIndex profile limits input footer bases)
    {record : PlannedRecord profile.parse α ε (narrow limits footer.fields.length) input} {err : BatchError ε}
    (read : index.readRecord record = .error err) : err.offset = record.original.descriptor.offset := by
  unfold RecordIndex.readRecord at read
  cases decoded : decodeRecordUsing index record with
  | error cause =>
    simp only [decoded, Except.mapError, Except.error.injEq] at read
    subst err
    rfl
  | ok result => simp [decoded, Except.mapError] at read

theorem observe_failureUsing {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes} {footer : Arrow.Dictionary.Lz4MixedValueFileFooter} {bases : Bases}
    (index : RecordIndex profile limits input footer bases)
    {err : BatchError ε} (failed : index.observe.failure = some err) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error err ∧
      ∃ descriptor, footer.records[n]? = some descriptor ∧ err.offset = descriptor.offset := by
  have indexed : index.readBatchAt index.observe.batches.length = .error err :=
    (Arrow.Dictionary.File.Internal.observePrefix_indexed index.readRecord index.records).2.2 err failed
  refine ⟨indexed, ?_⟩
  unfold RecordIndex.readBatchAt at indexed
  cases selected : index.records[index.observe.batches.length]? with
  | none => simp [selected, Option.mapM, Pure.pure, Except.pure] at indexed
  | some record =>
    have failedRecord : index.readRecord record = .error err := by
      cases decoded : index.readRecord record <;>
        simp_all [Option.mapM, Functor.map, Except.map]
    exact ⟨record.original.descriptor, descriptor_at index selected, record_failure_offset index failedRecord⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed
