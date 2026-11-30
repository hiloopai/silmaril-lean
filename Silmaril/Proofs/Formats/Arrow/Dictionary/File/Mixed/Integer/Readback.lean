module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Many.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.Layout.Thms
import Silmaril.Prelude.Bytes.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Integer

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.File (RecordBlock)
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed (Batch ObservedColumn DictionaryBatch signBit indexValue)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer (arity bufferIndex widthField)

private theorem descriptor_at {limits : File.Mixed.Integer.Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {record : RecordBlock (File.Many.narrow limits index.footer.fields.length) input}
    (selected : index.records[n]? = some record) : index.footer.records[n]? = some record.descriptor := by
  rw [← index.frames.recordOrder, List.getElem?_map]
  change index.records[n]?.map _ = _
  rw [selected]
  rfl

theorem base_exact {limits : File.Mixed.Integer.Limits} {input : KBytes} (index : Index limits input)
    {field : Dictionary.Field} {indexType : DictionaryIndexType} (member : IntegerMixedField.dictionary field indexType ∈ index.footer.fields) :
    ∃ base ∈ index.frames.baseBlocks, ∃ values,
      base.descriptor ∈ index.footer.dictionaries ∧
      Stream.MessageWire (File.Many.narrow limits index.footer.fields.length) input base.descriptor.offset
        (base.descriptor.metadataLength - 8) base.block.message ∧
      base.block.message.bodyLength = base.descriptor.bodyLength ∧
      base.block.message.kind = .dictionary field.id false ∧
      index.bases.lookup field.id = some values ∧
      ∃ column, Stream.ColumnWire input (base.descriptor.offset + base.descriptor.metadataLength)
        base.block.message Stream.Internal.valueField column ∧ values = column.map Stream.utf8? := by
  rw [← index.bindings.property] at member
  obtain ⟨binding, _, equal⟩ := List.mem_map.mp member
  have found : ∃ values, index.bases.lookup field.id = some values := by
    rcases binding with ⟨binding, signed⟩
    cases binding with
    | plain => contradiction
    | dictionary bound width cells lookup => cases equal; exact ⟨cells.toList, lookup⟩
  obtain ⟨values, found⟩ := found
  obtain ⟨base, belongs, wire, extent, kind, body⟩ :=
    index.frames.decoded.lookup_exact index.span.source found
  have descriptor : base.descriptor ∈ index.footer.dictionaries := by
    rw [← index.frames.baseOrder]
    exact List.mem_map_of_mem belongs
  exact ⟨base, belongs, values, descriptor, wire, extent, kind, found, body⟩

theorem readBatchAt_exact {limits : File.Mixed.Integer.Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {batch : Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.records[n]? = some record ∧ index.footer.records[n]? = some record.descriptor ∧
      Stream.MessageWire (File.Many.narrow limits index.footer.fields.length) input record.descriptor.offset
        (record.descriptor.metadataLength - 8) record.block.message ∧
      record.block.message.bodyLength = record.descriptor.bodyLength ∧ record.block.message.kind = .record ∧
      ∃ body, body.wf = true ∧ body.len = record.descriptor.bodyLength ∧
        body.toList =
          (input.toList.drop (record.descriptor.offset + record.descriptor.metadataLength)).take
            record.descriptor.bodyLength ∧
        record.block.message.metadata.Fits (index.footer.fields.map (Stream.Mixed.Signed.layoutField ∘ widthField)) body.len ∧
        Stream.Mixed.Integer.ColumnsWire index.bases body index.footer.fields record.block.message.metadata.nodes
          record.block.message.metadata.buffers batch := by
  unfold Index.readBatchAt at read
  cases selected : index.records[n]? with
  | none => simp [selected, Option.mapM, Pure.pure, Except.pure] at read
  | some record =>
    have decoded : Stream.Mixed.Integer.Internal.decodeRecord (File.Many.narrow limits index.footer.fields.length) input
        (record.descriptor.offset + record.descriptor.metadataLength) index.bindings.val
        record.block.message = .ok batch := by
      simp only [selected, Option.mapM, Index.readRecord] at read
      cases raw : Stream.Mixed.Integer.Internal.decodeRecord (File.Many.narrow limits index.footer.fields.length) input
        (record.descriptor.offset + record.descriptor.metadataLength) index.bindings.val
        record.block.message <;> simp_all [Except.mapError, Functor.map, Except.map]
    obtain ⟨body, checked, fits, columns⟩ := Stream.Mixed.Integer.Internal.decode_record_slice decoded
    rw [index.bindings.property] at fits columns
    have original := body_exact index.span.source checked
    have ⟨_, _, _, bound, slice⟩ := (readBody_iff ..).mp checked
    have wf := slice ▸ KBytes.wf_slice input _ _ index.span.source bound
    refine ⟨record, rfl, descriptor_at index selected, record.block.wire index.span.source,
      record.block.bodyLength, record.kind, body, wf, original.1.trans record.block.bodyLength, ?_, fits, columns⟩
    simpa only [← record.block.bodyLength] using original.2

theorem readBatchAt_field {limits : File.Mixed.Integer.Limits} {input : KBytes} (index : Index limits input)
    {n position : Nat} {batch : Batch} {field : IntegerMixedField} {column : ObservedColumn}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some field) (columnAt : batch[position]? = some column) :
    ∃ descriptor message body node,
      index.footer.records[n]? = some descriptor ∧
      Stream.MessageWire (File.Many.narrow limits index.footer.fields.length) input descriptor.offset
        (descriptor.metadataLength - 8) message ∧
      body.len = descriptor.bodyLength ∧
      body.toList = (input.toList.drop (descriptor.offset + descriptor.metadataLength)).take descriptor.bodyLength ∧
      message.metadata.nodes[position]? = some node ∧
      let descriptors := (message.metadata.buffers.drop (bufferIndex index.footer.fields position)).take (arity field)
      Stream.Mixed.Integer.ColumnWire index.bases body field node descriptors column ∧
        ∀ buffer ∈ descriptors, (Body.sliceBuffer body buffer).wf = true ∧
          (Body.sliceBuffer body buffer).toList =
          (input.toList.drop (descriptor.offset + descriptor.metadataLength + buffer.offset)).take buffer.length := by
  obtain ⟨record, _, selected, frame, _, _, body, wf, length, bytes, fits, columns⟩ := readBatchAt_exact index read
  have fieldBound : position < index.footer.fields.length :=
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

theorem readBatchAt_slot {limits : File.Mixed.Integer.Limits} {input : KBytes} (index : Index limits input)
    {n position row : Nat} {batch : Batch} {field : Dictionary.Field} {indexType : DictionaryIndexType}
    {column : DictionaryBatch} {slot : Option Int} (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some (.dictionary field indexType))
    (columnAt : batch[position]? = some (.dictionary column)) (slotAt : column.indices[row]? = some slot) :
    ∃ descriptor message body bitmap data valid word base,
      index.footer.records[n]? = some descriptor ∧
      Stream.MessageWire (File.Many.narrow limits index.footer.fields.length) input descriptor.offset
        (descriptor.metadataLength - 8) message ∧
      body.toList = (input.toList.drop (descriptor.offset + descriptor.metadataLength)).take descriptor.bodyLength ∧
      (message.metadata.buffers.drop (bufferIndex index.footer.fields position)).take 2 = [bitmap, data] ∧
      Body.validAt (Body.sliceBuffer body bitmap) row = some valid ∧
      word = KBytes.leVal ((input.toList.drop
        (descriptor.offset + descriptor.metadataLength + data.offset + indexType.width.bytes * row)).take indexType.width.bytes) ∧
      word < 2 * signBit indexType.width ∧
      slot = (if valid then some (indexValue indexType.signed indexType.width word) else none) ∧
      index.bases.lookup field.id = some base ∧
      Stream.Mixed.Signed.referenceExpand base column.indices = some column.values := by
  obtain ⟨descriptor, message, body, node, selected, frame, _, bodyBytes, _, fieldWire, buffers⟩ :=
    readBatchAt_field index read fieldAt columnAt
  obtain ⟨bitmap, data, base, span, lookup, indices, expanded⟩ := fieldWire
  have dataMember : data ∈ (message.metadata.buffers.drop (bufferIndex index.footer.fields position)).take
      (arity (.dictionary field indexType)) := by simp [span]
  obtain ⟨wf, bytes⟩ := buffers data dataMember
  obtain ⟨valid, word, validity, wordAt, bound, decoded⟩ := Stream.Mixed.Signed.IndexColumnWireWith.cell_at indices slotAt
  refine ⟨descriptor, message, body, bitmap, data, valid, word, base, selected, frame, bodyBytes, span,
    validity, ?_, bound, decoded, lookup, expanded⟩
  exact File.Internal.window_word wf (by simpa only [Body.sliceBuffer, KBytes.len_slice] using bytes) wordAt

private theorem failed_record {limits : File.Mixed.Integer.Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {error : BatchError} (failed : index.readBatchAt n = .error error) :
    ∃ record, index.records[n]? = some record ∧ error.offset = record.descriptor.offset ∧
      Stream.Mixed.Integer.Internal.decodeRecord (File.Many.narrow limits index.footer.fields.length) input
        (record.descriptor.offset + record.descriptor.metadataLength) index.bindings.val
        record.block.message = .error error.cause := by
  unfold Index.readBatchAt at failed
  cases selected : index.records[n]? with
  | none => simp [selected, Option.mapM, Pure.pure, Except.pure] at failed
  | some record =>
    simp only [selected, Option.mapM, Index.readRecord] at failed
    cases raw : Stream.Mixed.Integer.Internal.decodeRecord (File.Many.narrow limits index.footer.fields.length) input
        (record.descriptor.offset + record.descriptor.metadataLength) index.bindings.val record.block.message with
    | ok batch => simp [raw, Except.mapError, Functor.map, Except.map] at failed
    | error cause =>
      have same : File.Mixed.Signed.BatchError.mk record.descriptor.offset cause = error := by
        simpa [raw, Except.mapError, Functor.map, Except.map] using failed
      subst error
      exact ⟨record, rfl, rfl, raw⟩

theorem readBatchAt_field_failure {limits : File.Mixed.Integer.Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {error : BatchError} (failed : index.readBatchAt n = .error error)
    (fieldError : match error.cause with | .stream _ => False | _ => True) :
    ∃ record : RecordBlock (File.Many.narrow limits index.footer.fields.length) input,
      index.footer.records[n]? = some record.descriptor ∧ error.offset = record.descriptor.offset ∧
      Stream.MessageWire (File.Many.narrow limits index.footer.fields.length) input record.descriptor.offset
        (record.descriptor.metadataLength - 8) record.block.message ∧
      ∃ body, body.len = record.descriptor.bodyLength ∧
        body.toList = (input.toList.drop (record.descriptor.offset + record.descriptor.metadataLength)).take
          record.descriptor.bodyLength ∧
        record.block.message.metadata.Fits (index.footer.fields.map (Stream.Mixed.Signed.layoutField ∘ widthField))
          body.len ∧
        Stream.Mixed.Integer.FirstFieldFailure body 0 index.bindings.val
          record.block.message.metadata.nodes record.block.message.metadata.buffers error.cause := by
  obtain ⟨record, selected, offset, raw⟩ := failed_record index failed
  obtain ⟨body, checked, fits, first⟩ := Stream.Mixed.Integer.Internal.decode_first_field_failure fieldError raw
  have layout : record.block.message.metadata.Fits
      ((index.bindings.val.map Stream.Mixed.Integer.Internal.Binding.field).map
        (Stream.Mixed.Signed.layoutField ∘ widthField)) body.len := by
    simpa only [List.map_map, Function.comp_def] using fits
  rw [index.bindings.property] at layout
  have bytes := body_exact index.span.source checked
  exact ⟨record, descriptor_at index selected, offset, record.block.wire index.span.source, body,
    bytes.1.trans record.block.bodyLength, by simpa only [record.block.bodyLength] using bytes.2, layout, first⟩

theorem observe_failure {limits : File.Mixed.Integer.Limits} {input : KBytes} (index : Index limits input)
    {error : BatchError} (failed : index.observe.failure = some error) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error error ∧
      ∃ descriptor, index.footer.records[n]? = some descriptor ∧ error.offset = descriptor.offset := by
  have same := (File.Internal.observePrefix_indexed index.readRecord index.records).2.2 error failed
  obtain ⟨record, selected, offset, _⟩ := failed_record index same
  exact ⟨same, record.descriptor, descriptor_at index selected, offset⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Integer
