module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Signed.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Signed.Readback
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.FileReader.Thms

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Signed

open Stream.Mixed.Signed (Batch ObservedColumn DictionaryBatch arity bufferIndex signBit signedWord)

theorem Index.footer_exact {limits : Limits} {input : KBytes} (index : Index limits input) :
    (input.slice index.span.start index.span.length).toList =
      (input.toList.drop index.span.start).take index.span.length ∧
    readSignedMixedFileFooter limits.file.ipc (input.slice index.span.start index.span.length) = .ok index.footer :=
  ⟨index.span.bytes_exact, index.footerRead⟩

theorem Index.block_order {limits : Limits} {input : KBytes} (index : Index limits input) :
    List.Pairwise (fun earlier later : FileBlock => earlier.endOffset ≤ later.offset)
      ((Many.physicalLayoutOf index.footer.dictionaries index.footer.records).map Prod.snd) :=
  index.layout.fits.block_order

/-- The base for a declared ID decodes from its own original footer block. -/
theorem Index.base_exact {limits : Limits} {input : KBytes} (index : Index limits input)
    {field : Field} {width : IndexWidth} (member : SignedMixedField.dictionary field width ∈ index.footer.fields) :
    ∃ base ∈ index.frames.baseBlocks, ∃ values,
      base.descriptor ∈ index.footer.dictionaries ∧
      Stream.MessageWire (Many.narrow limits index.footer.fields.length) input base.descriptor.offset
        (base.descriptor.metadataLength - 8) base.block.message ∧
      base.block.message.bodyLength = base.descriptor.bodyLength ∧
      base.block.message.kind = .dictionary field.id false ∧
      index.bases.lookup field.id = some values ∧
      ∃ column, Stream.ColumnWire input (base.descriptor.offset + base.descriptor.metadataLength)
        base.block.message Stream.Internal.valueField column ∧ values = column.map Stream.utf8? :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Signed.base_exact index member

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
        record.block.message.metadata.Fits (index.footer.fields.map Stream.Mixed.Signed.layoutField) body.len ∧
        Stream.Mixed.Signed.ColumnsWire index.bases body index.footer.fields record.block.message.metadata.nodes
          record.block.message.metadata.buffers batch :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Signed.readBatchAt_exact index read

/-- Select a field by schema position inside the indexed record's original
body. Its buffer span starts after the arities of the preceding fields. -/
theorem Index.readBatchAt_field {limits : Limits} {input : KBytes} (index : Index limits input)
    {n position : Nat} {batch : Batch} {field : SignedMixedField} {column : ObservedColumn}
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
      Stream.Mixed.Signed.ColumnWire index.bases body field node descriptors column ∧
        ∀ buffer ∈ descriptors, (Body.sliceBuffer body buffer).wf = true ∧
          (Body.sliceBuffer body buffer).toList =
          (input.toList.drop (descriptor.offset + descriptor.metadataLength + buffer.offset)).take buffer.length :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Signed.readBatchAt_field index read fieldAt columnAt

/-- A signed slot uses the full width-sized little-endian word at its
absolute byte offset in the original file. -/
theorem Index.readBatchAt_slot {limits : Limits} {input : KBytes} (index : Index limits input)
    {n position row : Nat} {batch : Batch} {field : Field} {width : IndexWidth}
    {column : DictionaryBatch} {slot : Option Int} (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some (.dictionary field width))
    (columnAt : batch[position]? = some (.dictionary column)) (slotAt : column.indices[row]? = some slot) :
    ∃ descriptor message body bitmap data valid word,
      index.footer.records[n]? = some descriptor ∧
      Stream.MessageWire (Many.narrow limits index.footer.fields.length) input descriptor.offset
        (descriptor.metadataLength - 8) message ∧
      body.toList = (input.toList.drop (descriptor.offset + descriptor.metadataLength)).take descriptor.bodyLength ∧
      (message.metadata.buffers.drop (bufferIndex index.footer.fields position)).take 2 = [bitmap, data] ∧
      Body.validAt (Body.sliceBuffer body bitmap) row = some valid ∧
      word = KBytes.leVal ((input.toList.drop
        (descriptor.offset + descriptor.metadataLength + data.offset + width.bytes * row)).take width.bytes) ∧
      word < 2 * signBit width ∧ slot = (if valid then some (signedWord width word) else none) :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Signed.readBatchAt_slot index read fieldAt columnAt slotAt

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
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Signed.observe_failure index failed

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Signed
