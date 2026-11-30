module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Integer.Readback
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.FileReader.Thms

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer

open Stream.Mixed.Signed (Batch ObservedColumn DictionaryBatch signBit indexValue)
open Stream.Mixed.Integer (arity bufferIndex widthField)

theorem Index.footer_exact {limits : Limits} {input : KBytes} (index : Index limits input) :
    (input.slice index.span.start index.span.length).toList =
      (input.toList.drop index.span.start).take index.span.length ∧
    readIntegerMixedFileFooter limits.file.ipc (input.slice index.span.start index.span.length) = .ok index.footer :=
  ⟨index.span.bytes_exact, index.footerRead⟩

theorem Index.block_order {limits : Limits} {input : KBytes} (index : Index limits input) :
    List.Pairwise (fun earlier later : FileBlock => earlier.endOffset ≤ later.offset)
      ((Many.physicalLayoutOf index.footer.dictionaries index.footer.records).map Prod.snd) :=
  index.layout.fits.block_order

/-- The base for a declared ID decodes from its own original footer block. -/
theorem Index.base_exact {limits : Limits} {input : KBytes} (index : Index limits input)
    {field : Field} {indexType : DictionaryIndexType} (member : IntegerMixedField.dictionary field indexType ∈ index.footer.fields) :
    ∃ base ∈ index.frames.baseBlocks, ∃ values,
      base.descriptor ∈ index.footer.dictionaries ∧
      Stream.MessageWire (Many.narrow limits index.footer.fields.length) input base.descriptor.offset
        (base.descriptor.metadataLength - 8) base.block.message ∧
      base.block.message.bodyLength = base.descriptor.bodyLength ∧
      base.block.message.kind = .dictionary field.id false ∧
      index.bases.lookup field.id = some values ∧
      ∃ column, Stream.ColumnWire input (base.descriptor.offset + base.descriptor.metadataLength)
        base.block.message Stream.Internal.valueField column ∧ values = column.map Stream.utf8? :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Integer.base_exact index member

/-- The chosen footer descriptor identifies the original frame and its
typed record body. -/
theorem Index.readBatchAt_exact {limits : Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {batch : Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.records[n]? = some record ∧ index.footer.records[n]? = some record.descriptor ∧
      Stream.MessageWire (Many.narrow limits index.footer.fields.length) input record.descriptor.offset
        (record.descriptor.metadataLength - 8) record.block.message ∧
      record.block.message.bodyLength = record.descriptor.bodyLength ∧ record.block.message.kind = .record ∧
      ∃ body, body.wf = true ∧ body.len = record.descriptor.bodyLength ∧
        body.toList =
          (input.toList.drop (record.descriptor.offset + record.descriptor.metadataLength)).take
            record.descriptor.bodyLength ∧
        record.block.message.metadata.Fits (index.footer.fields.map (Stream.Mixed.Signed.layoutField ∘ widthField)) body.len ∧
        Stream.Mixed.Integer.ColumnsWire index.bases body index.footer.fields record.block.message.metadata.nodes
          record.block.message.metadata.buffers batch :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Integer.readBatchAt_exact index read

/-- Select a field by schema position inside the indexed record's original
body. Its buffer span starts after the arities of the preceding fields. -/
theorem Index.readBatchAt_field {limits : Limits} {input : KBytes} (index : Index limits input)
    {n position : Nat} {batch : Batch} {field : IntegerMixedField} {column : ObservedColumn}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some field) (columnAt : batch[position]? = some column) :
    ∃ descriptor message body node,
      index.footer.records[n]? = some descriptor ∧
      Stream.MessageWire (Many.narrow limits index.footer.fields.length) input descriptor.offset
        (descriptor.metadataLength - 8) message ∧
      body.len = descriptor.bodyLength ∧
      body.toList = (input.toList.drop (descriptor.offset + descriptor.metadataLength)).take descriptor.bodyLength ∧
      message.metadata.nodes[position]? = some node ∧
      let descriptors := (message.metadata.buffers.drop (bufferIndex index.footer.fields position)).take (arity field)
      Stream.Mixed.Integer.ColumnWire index.bases body field node descriptors column ∧
        ∀ buffer ∈ descriptors, (Body.sliceBuffer body buffer).wf = true ∧
          (Body.sliceBuffer body buffer).toList =
          (input.toList.drop (descriptor.offset + descriptor.metadataLength + buffer.offset)).take buffer.length :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Integer.readBatchAt_field index read fieldAt columnAt

/-- An integer slot uses the full width-sized little-endian word at its
absolute byte offset in the original file. -/
theorem Index.readBatchAt_slot {limits : Limits} {input : KBytes} (index : Index limits input)
    {n position row : Nat} {batch : Batch} {field : Field} {indexType : DictionaryIndexType}
    {column : DictionaryBatch} {slot : Option Int} (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some (.dictionary field indexType))
    (columnAt : batch[position]? = some (.dictionary column)) (slotAt : column.indices[row]? = some slot) :
    ∃ descriptor message body bitmap data valid word base,
      index.footer.records[n]? = some descriptor ∧
      Stream.MessageWire (Many.narrow limits index.footer.fields.length) input descriptor.offset
        (descriptor.metadataLength - 8) message ∧
      body.toList = (input.toList.drop (descriptor.offset + descriptor.metadataLength)).take descriptor.bodyLength ∧
      (message.metadata.buffers.drop (bufferIndex index.footer.fields position)).take 2 = [bitmap, data] ∧
      Body.validAt (Body.sliceBuffer body bitmap) row = some valid ∧
      word = KBytes.leVal ((input.toList.drop
        (descriptor.offset + descriptor.metadataLength + data.offset + indexType.width.bytes * row)).take indexType.width.bytes) ∧
      word < 2 * signBit indexType.width ∧
      slot = (if valid then some (indexValue indexType.signed indexType.width word) else none) ∧
      index.bases.lookup field.id = some base ∧
      Stream.Mixed.Signed.referenceExpand base column.indices = some column.values :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Integer.readBatchAt_slot index read fieldAt columnAt slotAt

/-- A localized column or index refusal refers to a checked original
record body, after successfully reading its earlier fields. -/
theorem Index.readBatchAt_field_failure {limits : Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {error : BatchError} (failed : index.readBatchAt n = .error error)
    (fieldError : match error.cause with | .stream _ => False | _ => True) :
    ∃ record : RecordBlock (Many.narrow limits index.footer.fields.length) input,
      index.footer.records[n]? = some record.descriptor ∧ error.offset = record.descriptor.offset ∧
      Stream.MessageWire (Many.narrow limits index.footer.fields.length) input record.descriptor.offset
        (record.descriptor.metadataLength - 8) record.block.message ∧
      ∃ body, body.len = record.descriptor.bodyLength ∧
        body.toList = (input.toList.drop (record.descriptor.offset + record.descriptor.metadataLength)).take
          record.descriptor.bodyLength ∧
        record.block.message.metadata.Fits (index.footer.fields.map (Stream.Mixed.Signed.layoutField ∘ widthField))
          body.len ∧
        Stream.Mixed.Integer.FirstFieldFailure body 0 index.bindings.val
          record.block.message.metadata.nodes record.block.message.metadata.buffers error.cause :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Integer.readBatchAt_field_failure index failed fieldError

theorem Index.observe_indexed {limits : Limits} {input : KBytes} (index : Index limits input) :
    (∀ n, n < index.observe.batches.length → index.readBatchAt n = .ok index.observe.batches[n]?) ∧
    (index.observe.failure = none → ∀ n, index.readBatchAt n = .ok index.observe.batches[n]?) := by
  have projection := File.Internal.observePrefix_indexed index.readRecord index.records
  exact ⟨projection.1, projection.2.1⟩

/-- The prefix length is the first failed footer ordinal. Its indexed read
returns the same error at the descriptor's absolute offset. -/
theorem Index.observe_failure {limits : Limits} {input : KBytes} (index : Index limits input)
    {error : BatchError} (failed : index.observe.failure = some error) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error error ∧
      ∃ descriptor, index.footer.records[n]? = some descriptor ∧ error.offset = descriptor.offset :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Integer.observe_failure index failed

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer
