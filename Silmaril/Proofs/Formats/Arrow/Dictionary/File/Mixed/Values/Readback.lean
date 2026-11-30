module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.Layout.Thms
import Silmaril.Prelude.Bytes.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.File (RecordBlock)
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed (Indices signBit indexValue)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values (Bases Batch ObservedColumn TypedColumn
  arity physical bufferIndex baseField CellHasType)
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Internal (BasesDecoded declarations)
open Silmaril.Formats.Arrow.Dictionary.File.Many (BaseBlock)

private theorem descriptor_at {limits : File.Limits} {input : KBytes} {fields : List MixedValueField}
    {bases : Bases} {descriptors : List FileBlock} (index : RecordIndex limits input fields bases descriptors)
    {n : Nat} {record : RecordBlock limits input}
    (selected : index.records[n]? = some record) : descriptors[n]? = some record.descriptor := by
  rw [← index.recordOrder, List.getElem?_map]
  change index.records[n]?.map _ = _
  rw [selected]
  rfl

private theorem decoded_lookup {limits : Stream.Limits} {input : KBytes}
    {kinds : List (Int × FieldType)} {blocks : List (BaseBlock limits input)}
    {bases : Bases} {id : Int} {values : TypedColumn} (decoded : BasesDecoded kinds blocks bases)
    (wf : input.wf = true) (found : bases.lookup id = some values) :
    ∃ (n : Nat) (base : BaseBlock limits input), blocks[n]? = some base ∧ base.id = id ∧ kinds.lookup id = some values.kind ∧
      Stream.ColumnWire input (base.descriptor.offset + base.descriptor.metadataLength)
        base.block.message (baseField values.kind) values.cells := by
  induction decoded with
  | nil => contradiction
  | @cons base rest kind column tail declared read suffix ih =>
    by_cases key : id = base.id
    · subst id
      have exactValue : column = values := by simpa [List.lookup_cons] using found
      subst column
      obtain ⟨kindEq, wire⟩ := Stream.Mixed.Values.Internal.read_base_wire wf read
      exact ⟨0, base, rfl, rfl, kindEq.symm ▸ declared, kindEq.symm ▸ wire⟩
    · have different : (id == base.id) = false := beq_eq_false_iff_ne.mpr key
      obtain ⟨n, selected, atBase, idEq, declaredKind, wire⟩ := ih (by simpa [List.lookup_cons, different] using found)
      exact ⟨n + 1, selected, atBase, idEq, declaredKind, wire⟩

theorem base_exact {limits : File.Mixed.Values.Limits} {input : KBytes} (index : Index limits input)
    {id : Int} {values : TypedColumn} (found : index.bases.lookup id = some values) :
    ∃ (n : Nat) (base : BaseBlock (File.Many.narrow limits index.footer.fields.length) input),
      index.frames.baseBlocks[n]? = some base ∧ index.footer.dictionaries[n]? = some base.descriptor ∧
      (declarations index.footer.fields).lookup id = some values.kind ∧
      Stream.MessageWire (File.Many.narrow limits index.footer.fields.length) input base.descriptor.offset
        (base.descriptor.metadataLength - 8) base.block.message ∧
      base.block.message.bodyLength = base.descriptor.bodyLength ∧
      base.block.message.kind = .dictionary id false ∧
      Stream.ColumnWire input (base.descriptor.offset + base.descriptor.metadataLength)
        base.block.message (baseField values.kind) values.cells := by
  obtain ⟨n, base, selected, idEq, declared, body⟩ := decoded_lookup index.decoded index.span.source found
  have descriptor : index.footer.dictionaries[n]? = some base.descriptor := by
    rw [← index.frames.baseOrder, List.getElem?_map, selected]
    rfl
  exact ⟨n, base, selected, descriptor, declared, base.block.wire index.span.source,
    base.block.bodyLength, idEq ▸ base.kind, body⟩

theorem base_declared {limits : File.Limits} {input : KBytes} {fields : List MixedValueField}
    {bases : Bases} {descriptors : List FileBlock} (index : RecordIndex limits input fields bases descriptors)
    {field : Dictionary.Field} {kind : FieldType} {indexType : DictionaryIndexType}
    (member : MixedValueField.dictionary field kind indexType ∈ fields) :
    ∃ cells, bases.lookup field.id = some (TypedColumn.mk kind cells) := by
  rw [← index.bindings.property] at member
  obtain ⟨binding, _, equal⟩ := List.mem_map.mp member
  cases binding with
  | plain => contradiction
  | dictionary bound valueType encoding cells lookup =>
    cases equal
    exact ⟨cells.toList, lookup⟩

theorem readBatchAt_exact {limits : File.Limits} {input : KBytes} {fields : List MixedValueField}
    {bases : Bases} {descriptors : List FileBlock} (index : RecordIndex limits input fields bases descriptors)
    {n : Nat} {batch : Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.records[n]? = some record ∧ descriptors[n]? = some record.descriptor ∧
      Stream.MessageWire limits input record.descriptor.offset
        (record.descriptor.metadataLength - 8) record.block.message ∧
      record.block.message.bodyLength = record.descriptor.bodyLength ∧ record.block.message.kind = .record ∧
      ∃ body, body.wf = true ∧ body.len = record.descriptor.bodyLength ∧
        body.toList =
          (input.toList.drop (record.descriptor.offset + record.descriptor.metadataLength)).take
            record.descriptor.bodyLength ∧
        record.block.message.metadata.Fits (fields.map (Stream.Mixed.Signed.layoutField ∘ physical)) body.len ∧
        Stream.Mixed.Values.ColumnsWire bases body fields record.block.message.metadata.nodes
          record.block.message.metadata.buffers batch := by
  unfold RecordIndex.readBatchAt at read
  cases selected : index.records[n]? with
  | none => simp [selected, Option.mapM, Pure.pure, Except.pure] at read
  | some record =>
    have decoded : Stream.Mixed.Values.Internal.decodeRecord limits input
        (record.descriptor.offset + record.descriptor.metadataLength) index.bindings.val
        record.block.message = .ok batch := by
      simp only [selected, Option.mapM, RecordIndex.readRecord] at read
      cases raw : Stream.Mixed.Values.Internal.decodeRecord limits input
        (record.descriptor.offset + record.descriptor.metadataLength) index.bindings.val
        record.block.message <;> simp_all [Except.mapError, Functor.map, Except.map]
    obtain ⟨body, checked, fits, columns⟩ := Stream.Mixed.Values.Internal.decode_record_slice decoded
    rw [index.bindings.property] at fits columns
    have original := body_exact index.source checked
    have ⟨_, _, _, bound, slice⟩ := (readBody_iff ..).mp checked
    have wf := slice ▸ KBytes.wf_slice input _ _ index.source bound
    refine ⟨record, rfl, descriptor_at index selected, record.block.wire index.source,
      record.block.bodyLength, record.kind, body, wf, original.1.trans record.block.bodyLength, ?_, fits, columns⟩
    simpa only [← record.block.bodyLength] using original.2

theorem readBatchAt_field {limits : File.Limits} {input : KBytes} {fields : List MixedValueField}
    {bases : Bases} {descriptors : List FileBlock} (index : RecordIndex limits input fields bases descriptors)
    {n position : Nat} {batch : Batch} {field : MixedValueField} {column : ObservedColumn}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : fields[position]? = some field) (columnAt : batch[position]? = some column) :
    ∃ descriptor message body node,
      descriptors[n]? = some descriptor ∧
      Stream.MessageWire limits input descriptor.offset
        (descriptor.metadataLength - 8) message ∧
      body.len = descriptor.bodyLength ∧
      body.toList = (input.toList.drop (descriptor.offset + descriptor.metadataLength)).take descriptor.bodyLength ∧
      message.metadata.nodes[position]? = some node ∧
      let descriptors := (message.metadata.buffers.drop (bufferIndex fields position)).take (arity field)
      Stream.Mixed.Values.ColumnWire bases body field node descriptors column ∧
        ∀ buffer ∈ descriptors, (Body.sliceBuffer body buffer).wf = true ∧
          (Body.sliceBuffer body buffer).toList =
          (input.toList.drop (descriptor.offset + descriptor.metadataLength + buffer.offset)).take buffer.length := by
  obtain ⟨record, _, selected, frame, _, _, body, wf, length, bytes, fits, columns⟩ := readBatchAt_exact index read
  have fieldBound : position < fields.length :=
    (List.getElem?_eq_some_iff.mp fieldAt).1
  have nodeBound : position < record.block.message.metadata.nodes.length := by
    rw [fits.1, List.length_map]
    exact fieldBound
  have nodeAt := List.getElem?_eq_getElem nodeBound
  have values := columns.field_at fieldAt nodeAt columnAt
  refine ⟨record.descriptor, record.block.message, body, _, selected, frame, length, bytes, nodeAt, values, ?_⟩
  intro buffer member
  have bound := (fits.2.2.2.mem_fits (List.mem_of_mem_drop (List.mem_of_mem_take member))).2.2
  exact ⟨KBytes.wf_slice body _ _ wf bound,
    File.Internal.buffer_bytes wf (by simpa only [length] using bytes) bound⟩

theorem readBatchAt_slot {limits : File.Limits} {input : KBytes} {fields : List MixedValueField}
    {bases : Bases} {descriptors : List FileBlock} (index : RecordIndex limits input fields bases descriptors)
    {n position row : Nat} {batch : Batch} {field : Dictionary.Field} {indexType : DictionaryIndexType}
    {kind : FieldType} {indices : Indices} {values : TypedColumn} {slot : Option Int}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : fields[position]? = some (.dictionary field kind indexType))
    (columnAt : batch[position]? = some (.dictionary indices values)) (slotAt : indices[row]? = some slot) :
    ∃ descriptor message body bitmap data valid word base,
      descriptors[n]? = some descriptor ∧
      Stream.MessageWire limits input descriptor.offset
        (descriptor.metadataLength - 8) message ∧
      body.toList = (input.toList.drop (descriptor.offset + descriptor.metadataLength)).take descriptor.bodyLength ∧
      (message.metadata.buffers.drop (bufferIndex fields position)).take 2 = [bitmap, data] ∧
      Body.validAt (Body.sliceBuffer body bitmap) row = some valid ∧
      word = KBytes.leVal ((input.toList.drop
        (descriptor.offset + descriptor.metadataLength + data.offset + indexType.width.bytes * row)).take indexType.width.bytes) ∧
      word < 2 * signBit indexType.width ∧
      slot = (if valid then some (indexValue indexType.signed indexType.width word) else none) ∧
      bases.lookup field.id = some (TypedColumn.mk kind base) ∧ values.kind = kind ∧
      Stream.Mixed.Signed.referenceExpand base indices = some values.cells := by
  obtain ⟨descriptor, message, body, node, selected, frame, _, bodyBytes, _, fieldWire, buffers⟩ :=
    readBatchAt_field index read fieldAt columnAt
  obtain ⟨bitmap, data, base, span, lookup, indexWire, valueKind, expanded⟩ := fieldWire
  have dataMember : data ∈ (message.metadata.buffers.drop (bufferIndex fields position)).take
      (arity (.dictionary field kind indexType)) := by simp [span]
  obtain ⟨wf, bytes⟩ := buffers data dataMember
  obtain ⟨valid, word, validity, wordAt, bound, decoded⟩ := Stream.Mixed.Signed.IndexColumnWireWith.cell_at indexWire slotAt
  refine ⟨descriptor, message, body, bitmap, data, valid, word, base, selected, frame, bodyBytes, span,
    validity, ?_, bound, decoded, lookup, valueKind, expanded⟩
  exact File.Internal.window_word wf (by simpa only [Body.sliceBuffer, KBytes.len_slice] using bytes) wordAt

private theorem failed_record {limits : File.Limits} {input : KBytes} {fields : List MixedValueField}
    {bases : Bases} {descriptors : List FileBlock} (index : RecordIndex limits input fields bases descriptors)
    {n : Nat} {error : BatchError} (failed : index.readBatchAt n = .error error) :
    ∃ record, index.records[n]? = some record ∧ error.offset = record.descriptor.offset ∧
      Stream.Mixed.Values.Internal.decodeRecord limits input
        (record.descriptor.offset + record.descriptor.metadataLength) index.bindings.val
        record.block.message = .error error.cause := by
  unfold RecordIndex.readBatchAt at failed
  cases selected : index.records[n]? with
  | none => simp [selected, Option.mapM, Pure.pure, Except.pure] at failed
  | some record =>
    simp only [selected, Option.mapM, RecordIndex.readRecord] at failed
    cases raw : Stream.Mixed.Values.Internal.decodeRecord limits input
        (record.descriptor.offset + record.descriptor.metadataLength) index.bindings.val record.block.message with
    | ok batch => simp [raw, Except.mapError, Functor.map, Except.map] at failed
    | error cause =>
      have same : File.Mixed.Signed.BatchError.mk record.descriptor.offset cause = error := by
        simpa [raw, Except.mapError, Functor.map, Except.map] using failed
      subst error
      exact ⟨record, rfl, rfl, raw⟩

theorem readBatchAt_field_failure {limits : File.Limits} {input : KBytes} {fields : List MixedValueField}
    {bases : Bases} {descriptors : List FileBlock} (index : RecordIndex limits input fields bases descriptors)
    {n : Nat} {error : BatchError} (failed : index.readBatchAt n = .error error)
    (fieldError : match error.cause with | .stream _ => False | _ => True) :
    ∃ record : RecordBlock limits input,
      descriptors[n]? = some record.descriptor ∧ error.offset = record.descriptor.offset ∧
      Stream.MessageWire limits input record.descriptor.offset
        (record.descriptor.metadataLength - 8) record.block.message ∧
      ∃ body, body.len = record.descriptor.bodyLength ∧
        body.toList = (input.toList.drop (record.descriptor.offset + record.descriptor.metadataLength)).take
          record.descriptor.bodyLength ∧
        record.block.message.metadata.Fits (fields.map (Stream.Mixed.Signed.layoutField ∘ physical))
          body.len ∧
        Stream.Mixed.Values.FirstFieldFailure body 0 index.bindings.val
          record.block.message.metadata.nodes record.block.message.metadata.buffers error.cause := by
  obtain ⟨record, selected, offset, raw⟩ := failed_record index failed
  obtain ⟨body, checked, fits, first⟩ := Stream.Mixed.Values.Internal.decode_first_field_failure fieldError raw
  have layout : record.block.message.metadata.Fits
      ((index.bindings.val.map Stream.Mixed.Values.Internal.Binding.field).map
        (Stream.Mixed.Signed.layoutField ∘ physical)) body.len := by
    simpa only [List.map_map, Function.comp_def] using fits
  rw [index.bindings.property] at layout
  have bytes := body_exact index.source checked
  exact ⟨record, descriptor_at index selected, offset, record.block.wire index.source, body,
    bytes.1.trans record.block.bodyLength, by simpa only [record.block.bodyLength] using bytes.2, layout, first⟩

theorem observe_failure {limits : File.Limits} {input : KBytes} {fields : List MixedValueField}
    {bases : Bases} {descriptors : List FileBlock} (index : RecordIndex limits input fields bases descriptors)
    {error : BatchError} (failed : index.observe.failure = some error) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error error ∧
      ∃ descriptor, descriptors[n]? = some descriptor ∧ error.offset = descriptor.offset := by
  have same := (File.Internal.observePrefix_indexed index.readRecord index.records).2.2 error failed
  obtain ⟨record, selected, offset, _⟩ := failed_record index same
  exact ⟨same, record.descriptor, descriptor_at index selected, offset⟩

theorem dictionary_cells_typed {limits : File.Mixed.Values.Limits} {input : KBytes} (index : Index limits input)
    {n position : Nat} {batch : Batch} {field : Dictionary.Field} {kind : FieldType} {indexType : DictionaryIndexType}
    {indices : Indices} {values : TypedColumn} (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some (.dictionary field kind indexType))
    (columnAt : batch[position]? = some (.dictionary indices values))
    {cell : Option Value} (member : cell ∈ values.cells) : CellHasType kind cell := by
  obtain ⟨_, _, _, _, _, _, _, _, _, wire, _⟩ := readBatchAt_field index.recordIndex read fieldAt columnAt
  obtain ⟨_, _, cells, _, found, _, _, expanded⟩ := wire
  obtain ⟨_, _, _, _, _, _, _, _, original⟩ := base_exact index found
  exact Stream.Mixed.Values.expanded_cell_typed
    (fun _ => Stream.Mixed.Values.base_column_typed original) expanded member

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values
