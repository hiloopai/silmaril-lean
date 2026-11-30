module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Readback
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.FileReader.Thms

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed

open Stream.Mixed.Utf8 (Batch ObservedColumn)

theorem Index.footer_exact {limits : Limits} {input : KBytes} (index : Index limits input) :
    (input.slice index.span.start index.span.length).toList =
      (input.toList.drop index.span.start).take index.span.length ∧
    readMixedFileFooter limits.file.ipc (input.slice index.span.start index.span.length) = .ok index.footer :=
  ⟨index.span.bytes_exact, index.footerRead⟩

theorem Index.block_order {limits : Limits} {input : KBytes} (index : Index limits input) :
    List.Pairwise (fun earlier later : FileBlock => earlier.endOffset ≤ later.offset)
      ((Many.physicalLayoutOf index.footer.dictionaries index.footer.records).map Prod.snd) :=
  index.layout.fits.block_order

/-- The base for a declared ID decodes from its own original footer block. -/
theorem Index.base_exact {limits : Limits} {input : KBytes} (index : Index limits input)
    {field : Field} (member : MixedFlatField.dictionary field ∈ index.footer.fields) :
    ∃ base ∈ index.frames.baseBlocks, ∃ values,
      base.descriptor ∈ index.footer.dictionaries ∧
      Stream.MessageWire (Many.narrow limits index.footer.fields.length) input base.descriptor.offset
        (base.descriptor.metadataLength - 8) base.block.message ∧
      base.block.message.bodyLength = base.descriptor.bodyLength ∧
      base.block.message.kind = .dictionary field.id false ∧
      index.bases.lookup field.id = some values ∧
      ∃ column, Stream.ColumnWire input (base.descriptor.offset + base.descriptor.metadataLength)
        base.block.message Stream.Internal.valueField column ∧ values = column.map Stream.utf8? :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.base_exact index member

/-- The chosen footer descriptor identifies the original frame and its
typed record body. -/
theorem Index.readBatchAt_exact {limits : Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {batch : Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.records[n]? = some record ∧ index.footer.records[n]? = some record.descriptor ∧
      Stream.MessageWire (Many.narrow limits index.footer.fields.length) input record.descriptor.offset
        (record.descriptor.metadataLength - 8) record.block.message ∧
      record.block.message.bodyLength = record.descriptor.bodyLength ∧ record.block.message.kind = .record ∧
      Stream.Mixed.Utf8.RecordWire input (record.descriptor.offset + record.descriptor.metadataLength)
        index.footer.fields index.bases record.block.message batch :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.readBatchAt_exact index read

/-- Select a field by schema position inside the indexed record's original
body. Its buffer span starts after the arities of the preceding fields. -/
theorem Index.readBatchAt_field {limits : Limits} {input : KBytes} (index : Index limits input)
    {n position : Nat} {batch : Batch} {field : MixedFlatField} {column : ObservedColumn}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some field) (columnAt : batch[position]? = some column) :
    ∃ descriptor message body node buffers,
      index.footer.records[n]? = some descriptor ∧
      Stream.MessageWire (Many.narrow limits index.footer.fields.length) input descriptor.offset
        (descriptor.metadataLength - 8) message ∧
      body.len = descriptor.bodyLength ∧
      body.toList = (input.toList.drop (descriptor.offset + descriptor.metadataLength)).take descriptor.bodyLength ∧
      message.metadata.nodes[position]? = some node ∧
      Body.nextColumn body field.physical.type
        ((message.metadata.buffers.drop (Stream.Mixed.Utf8.bufferIndex index.footer.fields position)).take
          (Stream.Mixed.Utf8.arity field)) = some (buffers, []) ∧
      Stream.Mixed.Utf8.ColumnWire index.bases field node buffers column :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.readBatchAt_field index read fieldAt columnAt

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
  Proofs.Formats.Arrow.Dictionary.File.Mixed.observe_failure index failed

end Silmaril.Formats.Arrow.Dictionary.File.Mixed
