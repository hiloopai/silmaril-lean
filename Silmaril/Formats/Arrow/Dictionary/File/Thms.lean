module

public import Silmaril.Formats.Arrow.Dictionary.File.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Readback
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms

public section

namespace Silmaril.Formats.Arrow.Dictionary.File

/-- The indexed footer comes from the bounded original trailer span. -/
theorem Index.footer_exact {limits : Limits} {input : KBytes} (index : Index limits input) :
    (input.slice index.span.start index.span.length).toList =
      (input.toList.drop index.span.start).take index.span.length ∧
    Dictionary.readFileFooter limits.ipc (input.slice index.span.start index.span.length) =
      .ok index.footer :=
  ⟨index.span.bytes_exact, index.footerRead⟩

theorem Index.block_order {limits : Limits} {input : KBytes} (index : Index limits input) :
    List.Pairwise (fun earlier later : FileBlock => earlier.endOffset ≤ later.offset)
      ((physicalLayout index.footer).map Prod.snd) :=
  index.fits.block_order

/-- The base has the schema's ID, is full, and decodes from the checked
dictionary extent of the original file. -/
theorem Index.base_exact {limits : Limits} {input : KBytes} (index : Index limits input) :
    Stream.MessageWire limits input index.footer.dictionary.offset
      (index.footer.dictionary.metadataLength - 8) index.base.message ∧
    index.base.message.bodyLength = index.footer.dictionary.bodyLength ∧
    index.base.message.kind = .dictionary index.footer.field.id false ∧
    index.base.message.metadata.rowCount ≤ limits.entries ∧
    ∃ column, Stream.ColumnWire input (index.footer.dictionary.offset + index.footer.dictionary.metadataLength)
      index.base.message Stream.Internal.valueField column ∧ index.dictionary.toList = column.map Stream.utf8? :=
  ⟨Proofs.Formats.Arrow.Dictionary.File.block_wire index.base index.span.source, index.base.bodyLength,
    Stream.Internal.dictionary_wire index.span.source index.loaded⟩

theorem CheckedBlock.wire {limits : Limits} {input : KBytes} {descriptor : FileBlock}
    (block : CheckedBlock limits input descriptor) (wf : input.wf = true) :
    Stream.MessageWire limits input descriptor.offset (descriptor.metadataLength - 8) block.message :=
  Proofs.Formats.Arrow.Dictionary.File.block_wire block wf

/-- Metadata provenance for a checked block using an opt-in parser. -/
theorem CheckedBlock.wireUsing {limits : Limits} {input : KBytes} {descriptor : FileBlock}
    {parse : BatchParser} (block : CheckedBlock limits input descriptor parse) (wf : input.wf = true) :
    Stream.MessageWireUsing parse limits input descriptor.offset (descriptor.metadataLength - 8) block.message :=
  ⟨(readEnvelope_iff _ _ _ _ wf).mp block.envelope, metadata_exact wf block.envelope, block.metadata⟩

theorem CheckedBlock.metadataLength_atLeast {limits : Limits} {input : KBytes} {descriptor : FileBlock}
    {parse : BatchParser} (block : CheckedBlock limits input descriptor parse) (wf : input.wf = true) :
    8 ≤ descriptor.metadataLength := by
  have size := (block.wireUsing wf).envelope.2.2.2.2.1
  omega

theorem Internal.buffer_bytes {input body : KBytes} {start : Nat} {buffer : Buffer}
    (wf : body.wf = true) (bytes : body.toList = (input.toList.drop start).take body.len)
    (bound : buffer.offset + buffer.length ≤ body.len) :
    (Body.sliceBuffer body buffer).toList = (input.toList.drop (start + buffer.offset)).take buffer.length :=
  Proofs.Formats.Arrow.Dictionary.File.buffer_bytes wf bytes bound

theorem Internal.window_word {input data : KBytes} {start offset width word : Nat}
    (wf : data.wf = true) (bytes : data.toList = (input.toList.drop start).take data.len)
    (decoded : data.readLE offset width = some word) :
    word = KBytes.leVal ((input.toList.drop (start + offset)).take width) :=
  Proofs.Formats.Arrow.Dictionary.File.window_word wf bytes decoded

theorem Internal.observePrefix_indexed {α ε β : Type} (read : α → Except ε β) (records : List α) :
    let observed := Internal.observePrefix read records
    (∀ n : Nat, n < observed.1.length → records[n]?.mapM read = .ok observed.1[n]?) ∧
    (observed.2 = none → ∀ n : Nat, records[n]?.mapM read = .ok observed.1[n]?) ∧
    ∀ error, observed.2 = some error → records[observed.1.length]?.mapM read = .error error :=
  Proofs.Formats.Arrow.Dictionary.File.observePrefix_indexed read records

/-- A successful lookup reads the selected footer record's original Int32
column and expands its nullable indices against the one loaded dictionary. -/
theorem RecordIndex.readBatchAt_exact {limits : Limits} {input : KBytes}
    {field : Field} {descriptors : List FileBlock} (index : RecordIndex limits input field descriptors)
    {n : Nat} {batch : Stream.Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.records[n]? = some record ∧ descriptors[n]? = some record.descriptor ∧
      record.block.message.kind = .record ∧
      Stream.MessageWire limits input record.descriptor.offset
        (record.descriptor.metadataLength - 8) record.block.message ∧
      record.block.message.bodyLength = record.descriptor.bodyLength ∧
      (∃ column, Stream.ColumnWire input (record.descriptor.offset + record.descriptor.metadataLength)
        record.block.message (Stream.Internal.indexField field) column ∧
        batch.indices = column.map Stream.int32?) ∧
      batch.indices.length = record.block.message.metadata.rowCount ∧
      Stream.referenceExpand index.dictionary.toList batch.indices = some batch.values :=
  Proofs.Formats.Arrow.Dictionary.File.readBatchAt_exact index read

/-- Ordered observations agree with separate lookups throughout the prefix.
A complete observation also agrees for every out-of-range lookup. -/
theorem RecordIndex.observe_indexed {limits : Limits} {input : KBytes}
    {field : Field} {descriptors : List FileBlock} (index : RecordIndex limits input field descriptors) :
    (∀ n, n < index.observe.batches.length →
      index.readBatchAt n = .ok index.observe.batches[n]?) ∧
    (index.observe.failure = none → ∀ n, index.readBatchAt n = .ok index.observe.batches[n]?) :=
  Proofs.Formats.Arrow.Dictionary.File.observe_indexed index

/-- The first failure is reproducible by indexed lookup at the same ordinal,
with the same cause and the original footer descriptor's byte offset. -/
theorem RecordIndex.observe_failure {limits : Limits} {input : KBytes}
    {field : Field} {descriptors : List FileBlock} (index : RecordIndex limits input field descriptors)
    {error : BatchError} (failed : index.observe.failure = some error) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error error ∧
      ∃ descriptor, descriptors[n]? = some descriptor ∧ error.offset = descriptor.offset :=
  Proofs.Formats.Arrow.Dictionary.File.observe_failure index failed

/-- A successful lookup reads the selected footer record's original Int32
column and expands its nullable indices against the one loaded dictionary. -/
theorem Index.readBatchAt_exact {limits : Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {batch : Stream.Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.records[n]? = some record ∧ index.footer.records[n]? = some record.descriptor ∧
      record.block.message.kind = .record ∧
      Stream.MessageWire limits input record.descriptor.offset
        (record.descriptor.metadataLength - 8) record.block.message ∧
      record.block.message.bodyLength = record.descriptor.bodyLength ∧
      (∃ column, Stream.ColumnWire input (record.descriptor.offset + record.descriptor.metadataLength)
        record.block.message (Stream.Internal.indexField index.footer.field) column ∧
        batch.indices = column.map Stream.int32?) ∧
      batch.indices.length = record.block.message.metadata.rowCount ∧
      Stream.referenceExpand index.dictionary.toList batch.indices = some batch.values :=
  RecordIndex.readBatchAt_exact index.recordIndex read

/-- Ordered observations agree with separate lookups throughout the prefix.
A complete observation also agrees for every out-of-range lookup. -/
theorem Index.observe_indexed {limits : Limits} {input : KBytes} (index : Index limits input) :
    (∀ n, n < index.observe.batches.length →
      index.readBatchAt n = .ok index.observe.batches[n]?) ∧
    (index.observe.failure = none → ∀ n, index.readBatchAt n = .ok index.observe.batches[n]?) :=
  RecordIndex.observe_indexed index.recordIndex

/-- The first failure is reproducible by indexed lookup at the same ordinal,
with the same cause and the original footer descriptor's byte offset. -/
theorem Index.observe_failure {limits : Limits} {input : KBytes} (index : Index limits input)
    {error : BatchError} (failed : index.observe.failure = some error) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error error ∧
      ∃ descriptor, index.footer.records[n]? = some descriptor ∧ error.offset = descriptor.offset :=
  RecordIndex.observe_failure index.recordIndex failed

end Silmaril.Formats.Arrow.Dictionary.File
