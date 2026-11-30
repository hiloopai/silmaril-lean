module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Many.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.File (RecordBlock)
open Silmaril.Formats.Arrow.Dictionary.File.Mixed
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8 (Batch ObservedColumn)

private theorem descriptor_at {limits : File.Mixed.Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {record : RecordBlock (File.Many.narrow limits index.footer.fields.length) input}
    (selected : index.records[n]? = some record) : index.footer.records[n]? = some record.descriptor := by
  rw [← index.frames.recordOrder, List.getElem?_map]
  change index.records[n]?.map _ = _
  rw [selected]
  rfl

theorem base_exact {limits : File.Mixed.Limits} {input : KBytes} (index : Index limits input)
    {field : Dictionary.Field} (member : MixedFlatField.dictionary field ∈ index.footer.fields) :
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
    cases binding with
    | plain => contradiction
    | dictionary bound cells lookup => cases equal; exact ⟨cells.toList, lookup⟩
  obtain ⟨values, found⟩ := found
  obtain ⟨base, belongs, wire, extent, kind, body⟩ :=
    index.frames.decoded.lookup_exact index.span.source found
  have descriptor : base.descriptor ∈ index.footer.dictionaries := by
    rw [← index.frames.baseOrder]
    exact List.mem_map_of_mem belongs
  exact ⟨base, belongs, values, descriptor, wire, extent, kind, found, body⟩

theorem readBatchAt_exact {limits : File.Mixed.Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {batch : Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.records[n]? = some record ∧ index.footer.records[n]? = some record.descriptor ∧
      Stream.MessageWire (File.Many.narrow limits index.footer.fields.length) input record.descriptor.offset
        (record.descriptor.metadataLength - 8) record.block.message ∧
      record.block.message.bodyLength = record.descriptor.bodyLength ∧ record.block.message.kind = .record ∧
      Stream.Mixed.Utf8.RecordWire input (record.descriptor.offset + record.descriptor.metadataLength)
        index.footer.fields index.bases record.block.message batch := by
  unfold Index.readBatchAt at read
  cases selected : index.records[n]? with
  | none => simp [selected, Option.mapM, Pure.pure, Except.pure] at read
  | some record =>
    have decoded : Stream.Mixed.Utf8.Internal.decodeRecord (bodyLimits limits index.footer.fields.length) input
        (record.descriptor.offset + record.descriptor.metadataLength) index.bindings.val
        record.block.message = .ok batch := by
      simp only [selected, Option.mapM, Index.readRecord] at read
      cases raw : Stream.Mixed.Utf8.Internal.decodeRecord (bodyLimits limits index.footer.fields.length) input
        (record.descriptor.offset + record.descriptor.metadataLength) index.bindings.val
        record.block.message <;> simp_all [Except.mapError, Functor.map, Except.map]
    have body := Stream.Mixed.Utf8.Internal.decode_record_wire index.span.source decoded
    rw [index.bindings.property] at body
    exact ⟨record, rfl, descriptor_at index selected, record.block.wire index.span.source,
      record.block.bodyLength, record.kind, body⟩

theorem readBatchAt_field {limits : File.Mixed.Limits} {input : KBytes} (index : Index limits input)
    {n position : Nat} {batch : Batch} {field : MixedFlatField} {column : ObservedColumn}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some field) (columnAt : batch[position]? = some column) :
    ∃ descriptor message body node buffers,
      index.footer.records[n]? = some descriptor ∧
      Stream.MessageWire (File.Many.narrow limits index.footer.fields.length) input descriptor.offset
        (descriptor.metadataLength - 8) message ∧
      body.len = descriptor.bodyLength ∧
      body.toList = (input.toList.drop (descriptor.offset + descriptor.metadataLength)).take descriptor.bodyLength ∧
      message.metadata.nodes[position]? = some node ∧
      Body.nextColumn body field.physical.type
        ((message.metadata.buffers.drop (Stream.Mixed.Utf8.bufferIndex index.footer.fields position)).take
          (Stream.Mixed.Utf8.arity field)) = some (buffers, []) ∧
      Stream.Mixed.Utf8.ColumnWire index.bases field node buffers column := by
  obtain ⟨record, _, selected, frame, extent, _, body, length, bytes, fits, columns⟩ := readBatchAt_exact index read
  have fieldBound : position < index.footer.fields.length :=
    (List.getElem?_eq_some_iff.mp fieldAt).1
  have nodeBound : position < record.block.message.metadata.nodes.length := by
    rw [fits.1, List.length_map]
    exact fieldBound
  have nodeAt := List.getElem?_eq_getElem nodeBound
  obtain ⟨buffers, span, values⟩ := columns.field_at fieldAt nodeAt columnAt
  exact ⟨record.descriptor, record.block.message, body, _, buffers, selected, frame,
    length.trans extent, by simpa only [extent] using bytes, nodeAt, span, values⟩

theorem observe_failure {limits : File.Mixed.Limits} {input : KBytes} (index : Index limits input)
    {error : BatchError} (failed : index.observe.failure = some error) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error error ∧
      ∃ descriptor, index.footer.records[n]? = some descriptor ∧ error.offset = descriptor.offset := by
  have same := (File.Internal.observePrefix_indexed index.readRecord index.records).2.2 error failed
  let n := index.observe.batches.length
  change index.records[n]?.mapM index.readRecord = .error error at same
  refine ⟨same, ?_⟩
  cases selected : index.records[n]? with
  | none => simp [selected, Option.mapM, Pure.pure, Except.pure] at same
  | some record =>
    refine ⟨record.descriptor, descriptor_at index selected, ?_⟩
    simp only [selected, Option.mapM, Index.readRecord] at same
    cases raw : Stream.Mixed.Utf8.Internal.decodeRecord (bodyLimits limits index.footer.fields.length) input
      (record.descriptor.offset + record.descriptor.metadataLength) index.bindings.val
      record.block.message <;> simp_all [Except.mapError, Functor.map, Except.map]
    exact (congrArg BatchError.offset same).symm

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed
