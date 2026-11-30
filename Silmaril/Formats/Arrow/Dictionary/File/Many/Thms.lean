module

public import Silmaril.Formats.Arrow.Dictionary.File.Many.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Many.Readback
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.FileReader.Thms

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Many

theorem Index.footer_exact {limits : Limits} {input : KBytes} (index : Index limits input) :
    (input.slice index.span.start index.span.length).toList =
      (input.toList.drop index.span.start).take index.span.length ∧
    Dictionary.readManyFileFooter limits.file.ipc (input.slice index.span.start index.span.length) =
      .ok index.footer :=
  ⟨index.span.bytes_exact, index.footerRead⟩

theorem physical_permutation (footer : ManyFileFooter) :
    (physicalLayout footer).Perm (taggedBlocks footer) :=
  List.mergeSort_perm _ _

/-- Every descriptor is in the checked physical list, whose ranges are disjoint. -/
theorem Index.block_order {limits : Limits} {input : KBytes} (index : Index limits input) :
    List.Pairwise (fun earlier later : FileBlock => earlier.endOffset ≤ later.offset)
      ((physicalLayout index.footer).map Prod.snd) :=
  index.fits.block_order

theorem BasesDecoded.lookup_exact {limits : File.Limits} {input : KBytes}
    {blocks : List (BaseBlock limits input)} {bases : Stream.Many.Bases} {id : Int}
    {values : Stream.DictionaryValues} (decoded : BasesDecoded blocks bases)
    (wf : input.wf = true) (found : bases.lookup id = some values) :
    ∃ base ∈ blocks,
      Stream.MessageWire limits input base.descriptor.offset (base.descriptor.metadataLength - 8)
        base.block.message ∧ base.block.message.bodyLength = base.descriptor.bodyLength ∧
      base.block.message.kind = .dictionary id false ∧
      ∃ column, Stream.ColumnWire input (base.descriptor.offset + base.descriptor.metadataLength)
        base.block.message Stream.Internal.valueField column ∧ values = column.map Stream.utf8? :=
  Proofs.Formats.Arrow.Dictionary.File.Many.base_lookup_exact decoded wf found

/-- Each schema ID resolves to a full base backed by its original
dictionary descriptor and typed Utf8 body. -/
theorem Index.base_exact {limits : Limits} {input : KBytes} (index : Index limits input)
    {field : Field} (member : field ∈ index.footer.fields) :
    ∃ base ∈ index.baseBlocks, ∃ values,
      base.descriptor ∈ index.footer.dictionaries ∧
      Stream.MessageWire (narrow limits index.footer.fields.length) input base.descriptor.offset
        (base.descriptor.metadataLength - 8) base.block.message ∧
      base.block.message.bodyLength = base.descriptor.bodyLength ∧
      base.block.message.kind = .dictionary field.id false ∧
      index.bases.lookup field.id = some values ∧
      ∃ column, Stream.ColumnWire input (base.descriptor.offset + base.descriptor.metadataLength)
        base.block.message Stream.Internal.valueField column ∧ values = column.map Stream.utf8? :=
  Proofs.Formats.Arrow.Dictionary.File.Many.base_exact index member

theorem RecordIndex.readBatchAt_exact {limits : File.Limits} {input : KBytes} {fields : List Field}
    {bases : Stream.Many.Bases} {descriptors : List FileBlock} (index : RecordIndex limits input fields bases descriptors)
    {n : Nat} {batch : Stream.Many.Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.records[n]? = some record ∧ descriptors[n]? = some record.descriptor ∧
      Stream.MessageWire limits input record.descriptor.offset (record.descriptor.metadataLength - 8)
        record.block.message ∧ record.block.message.bodyLength = record.descriptor.bodyLength ∧
      record.block.message.kind = .record ∧
      Stream.Many.RecordWire input (record.descriptor.offset + record.descriptor.metadataLength)
        fields bases record.block.message batch :=
  Proofs.Formats.Arrow.Dictionary.File.Many.readBatchAt_exact index read

theorem RecordIndex.observe_indexed {limits : File.Limits} {input : KBytes} {fields : List Field}
    {bases : Stream.Many.Bases} {descriptors : List FileBlock} (index : RecordIndex limits input fields bases descriptors) :
    (∀ n, n < index.observe.batches.length → index.readBatchAt n = .ok index.observe.batches[n]?) ∧
    (index.observe.failure = none → ∀ n, index.readBatchAt n = .ok index.observe.batches[n]?) := by
  have projection := File.Internal.observePrefix_indexed index.readRecord index.records
  exact ⟨projection.1, projection.2.1⟩

theorem RecordIndex.observe_failure {limits : File.Limits} {input : KBytes} {fields : List Field}
    {bases : Stream.Many.Bases} {descriptors : List FileBlock} (index : RecordIndex limits input fields bases descriptors)
    {error : BatchError} (failed : index.observe.failure = some error) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error error ∧
      ∃ descriptor, descriptors[n]? = some descriptor ∧ error.offset = descriptor.offset :=
  Proofs.Formats.Arrow.Dictionary.File.Many.observe_failure index failed

/-- A successful lookup reads the chosen footer record's original index
columns and expands them through the full bases named by the schema. -/
theorem Index.readBatchAt_exact {limits : Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {batch : Stream.Many.Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.records[n]? = some record ∧ index.footer.records[n]? = some record.descriptor ∧
      Stream.MessageWire (narrow limits index.footer.fields.length) input record.descriptor.offset
        (record.descriptor.metadataLength - 8) record.block.message ∧
      record.block.message.bodyLength = record.descriptor.bodyLength ∧
      record.block.message.kind = .record ∧
      Stream.Many.RecordWire input (record.descriptor.offset + record.descriptor.metadataLength)
        index.footer.fields index.bases record.block.message batch :=
  index.recordIndex.readBatchAt_exact read

theorem Index.observe_indexed {limits : Limits} {input : KBytes} (index : Index limits input) :
    (∀ n, n < index.observe.batches.length → index.readBatchAt n = .ok index.observe.batches[n]?) ∧
    (index.observe.failure = none → ∀ n, index.readBatchAt n = .ok index.observe.batches[n]?) :=
  index.recordIndex.observe_indexed

/-- The first failed sequential read reports the same error as its
indexed read, at the original footer descriptor's absolute offset. -/
theorem Index.observe_failure {limits : Limits} {input : KBytes} (index : Index limits input)
    {error : BatchError} (failed : index.observe.failure = some error) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error error ∧
      ∃ descriptor, index.footer.records[n]? = some descriptor ∧ error.offset = descriptor.offset :=
  index.recordIndex.observe_failure failed

end Silmaril.Formats.Arrow.Dictionary.File.Many
