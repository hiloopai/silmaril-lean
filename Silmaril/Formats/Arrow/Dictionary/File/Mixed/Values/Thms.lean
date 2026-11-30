module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Readback
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.FileReader.Thms

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values

open Stream.Mixed.Signed (Indices signBit indexValue)
open Stream.Mixed.Values (Bases Batch ObservedColumn TypedColumn arity bufferIndex physical baseField CellHasType)
open Many (BaseBlock)

theorem Index.footer_exact {limits : Limits} {input : KBytes} (index : Index limits input) :
    (input.slice index.span.start index.span.length).toList =
      (input.toList.drop index.span.start).take index.span.length ∧
    readMixedValueFileFooter limits.file.ipc (input.slice index.span.start index.span.length) = .ok index.footer :=
  ⟨index.span.bytes_exact, index.footerRead⟩

theorem Index.block_order {limits : Limits} {input : KBytes} (index : Index limits input) :
    List.Pairwise (fun earlier later : FileBlock => earlier.endOffset ≤ later.offset)
      ((Many.physicalLayoutOf index.footer.dictionaries index.footer.records).map Prod.snd) :=
  index.layout.fits.block_order

/-- Each dictionary binding agrees with the schema's declared value type. -/
theorem RecordIndex.dictionary_declared {limits : File.Limits} {input : KBytes} {fields : List MixedValueField}
    {bases : Bases} {descriptors : List FileBlock} (index : RecordIndex limits input fields bases descriptors)
    {field : Field} {kind : Arrow.FieldType} {indexType : DictionaryIndexType}
    (member : MixedValueField.dictionary field kind indexType ∈ fields) :
    ∃ cells, bases.lookup field.id = some (TypedColumn.mk kind cells) :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.base_declared index member

theorem RecordIndex.readBatchAt_exact {limits : File.Limits} {input : KBytes} {fields : List MixedValueField}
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
          record.block.message.metadata.buffers batch :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.readBatchAt_exact index read

theorem RecordIndex.readBatchAt_field {limits : File.Limits} {input : KBytes} {fields : List MixedValueField}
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
          (input.toList.drop (descriptor.offset + descriptor.metadataLength + buffer.offset)).take buffer.length :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.readBatchAt_field index read fieldAt columnAt

theorem RecordIndex.readBatchAt_slot {limits : File.Limits} {input : KBytes} {fields : List MixedValueField}
    {bases : Bases} {descriptors : List FileBlock} (index : RecordIndex limits input fields bases descriptors)
    {n position row : Nat} {batch : Batch} {field : Field} {indexType : DictionaryIndexType}
    {kind : Arrow.FieldType} {indices : Indices} {values : TypedColumn} {slot : Option Int}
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
      Stream.Mixed.Signed.referenceExpand base indices = some values.cells :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.readBatchAt_slot index read fieldAt columnAt slotAt

theorem RecordIndex.readBatchAt_field_failure {limits : File.Limits} {input : KBytes} {fields : List MixedValueField}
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
          record.block.message.metadata.nodes record.block.message.metadata.buffers error.cause :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.readBatchAt_field_failure index failed fieldError

theorem RecordIndex.observe_indexed {limits : File.Limits} {input : KBytes} {fields : List MixedValueField}
    {bases : Bases} {descriptors : List FileBlock} (index : RecordIndex limits input fields bases descriptors) :
    (∀ n, n < index.observe.batches.length → index.readBatchAt n = .ok index.observe.batches[n]?) ∧
    (index.observe.failure = none → ∀ n, index.readBatchAt n = .ok index.observe.batches[n]?) := by
  have projection := File.Internal.observePrefix_indexed index.readRecord index.records
  exact ⟨projection.1, projection.2.1⟩

theorem RecordIndex.observe_failure {limits : File.Limits} {input : KBytes} {fields : List MixedValueField}
    {bases : Bases} {descriptors : List FileBlock} (index : RecordIndex limits input fields bases descriptors)
    {error : BatchError} (failed : index.observe.failure = some error) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error error ∧
      ∃ descriptor, descriptors[n]? = some descriptor ∧ error.offset = descriptor.offset :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.observe_failure index failed

/-- Each declared field has a base of its own value type under its schema ID. -/
theorem Index.base_declared {limits : Limits} {input : KBytes} (index : Index limits input)
    {field : Field} {kind : Arrow.FieldType} {indexType : DictionaryIndexType}
    (member : MixedValueField.dictionary field kind indexType ∈ index.footer.fields) :
    ∃ cells, index.bases.lookup field.id = some (TypedColumn.mk kind cells) :=
  RecordIndex.dictionary_declared index.recordIndex member

/-- Typed lookup identifies its original dictionary-footer ordinal, extent
and checked base buffers. -/
theorem Index.base_exact {limits : Limits} {input : KBytes} (index : Index limits input)
    {id : Int} {values : TypedColumn} (found : index.bases.lookup id = some values) :
    ∃ (n : Nat) (base : BaseBlock (Many.narrow limits index.footer.fields.length) input),
      index.frames.baseBlocks[n]? = some base ∧ index.footer.dictionaries[n]? = some base.descriptor ∧
      (Internal.declarations index.footer.fields).lookup id = some values.kind ∧
      Stream.MessageWire (Many.narrow limits index.footer.fields.length) input base.descriptor.offset
        (base.descriptor.metadataLength - 8) base.block.message ∧
      base.block.message.bodyLength = base.descriptor.bodyLength ∧
      base.block.message.kind = .dictionary id false ∧
      Stream.ColumnWire input (base.descriptor.offset + base.descriptor.metadataLength)
        base.block.message (baseField values.kind) values.cells :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.base_exact index found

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
        record.block.message.metadata.Fits (index.footer.fields.map (Stream.Mixed.Signed.layoutField ∘ physical)) body.len ∧
        Stream.Mixed.Values.ColumnsWire index.bases body index.footer.fields record.block.message.metadata.nodes
          record.block.message.metadata.buffers batch :=
  RecordIndex.readBatchAt_exact index.recordIndex read

/-- Select a field by schema position inside the indexed record's original
body. Its buffer span starts after the arities of the preceding fields. -/
theorem Index.readBatchAt_field {limits : Limits} {input : KBytes} (index : Index limits input)
    {n position : Nat} {batch : Batch} {field : MixedValueField} {column : ObservedColumn}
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
      Stream.Mixed.Values.ColumnWire index.bases body field node descriptors column ∧
        ∀ buffer ∈ descriptors, (Body.sliceBuffer body buffer).wf = true ∧
          (Body.sliceBuffer body buffer).toList =
          (input.toList.drop (descriptor.offset + descriptor.metadataLength + buffer.offset)).take buffer.length :=
  RecordIndex.readBatchAt_field index.recordIndex read fieldAt columnAt

/-- An integer slot uses the full width-sized little-endian word at its
absolute byte offset in the original file. -/
theorem Index.readBatchAt_slot {limits : Limits} {input : KBytes} (index : Index limits input)
    {n position row : Nat} {batch : Batch} {field : Field} {indexType : DictionaryIndexType}
    {kind : Arrow.FieldType} {indices : Indices} {values : TypedColumn} {slot : Option Int}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some (.dictionary field kind indexType))
    (columnAt : batch[position]? = some (.dictionary indices values)) (slotAt : indices[row]? = some slot) :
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
      index.bases.lookup field.id = some (TypedColumn.mk kind base) ∧ values.kind = kind ∧
      Stream.Mixed.Signed.referenceExpand base indices = some values.cells :=
  RecordIndex.readBatchAt_slot index.recordIndex read fieldAt columnAt slotAt

/-- Each selected dictionary cell has the value type of its schema field. -/
theorem Index.dictionary_cells_typed {limits : Limits} {input : KBytes} (index : Index limits input)
    {n position : Nat} {batch : Batch} {field : Field} {kind : Arrow.FieldType} {indexType : DictionaryIndexType}
    {indices : Indices} {values : TypedColumn} (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some (.dictionary field kind indexType))
    (columnAt : batch[position]? = some (.dictionary indices values))
    {cell : Option Value} (member : cell ∈ values.cells) : CellHasType kind cell :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.dictionary_cells_typed index read fieldAt columnAt member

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
        record.block.message.metadata.Fits (index.footer.fields.map (Stream.Mixed.Signed.layoutField ∘ physical))
          body.len ∧
        Stream.Mixed.Values.FirstFieldFailure body 0 index.bindings.val
          record.block.message.metadata.nodes record.block.message.metadata.buffers error.cause :=
  RecordIndex.readBatchAt_field_failure index.recordIndex failed fieldError

theorem Index.observe_indexed {limits : Limits} {input : KBytes} (index : Index limits input) :
    (∀ n, n < index.observe.batches.length → index.readBatchAt n = .ok index.observe.batches[n]?) ∧
    (index.observe.failure = none → ∀ n, index.readBatchAt n = .ok index.observe.batches[n]?) :=
  index.recordIndex.observe_indexed

/-- The prefix length is the first failed footer ordinal. Its indexed read
returns the same error at the descriptor's absolute offset. -/
theorem Index.observe_failure {limits : Limits} {input : KBytes} (index : Index limits input)
    {error : BatchError} (failed : index.observe.failure = some error) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error error ∧
      ∃ descriptor, index.footer.records[n]? = some descriptor ∧ error.offset = descriptor.offset :=
  RecordIndex.observe_failure index.recordIndex failed

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values
