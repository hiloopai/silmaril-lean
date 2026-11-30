module

public import Silmaril.Formats.Arrow.Dictionary.File.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Delta.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Delta

theorem Index.footer_exact {limits : Limits} {input : KBytes} (index : Index limits input) :
    (input.slice index.span.start index.span.length).toList =
      (input.toList.drop index.span.start).take index.span.length ∧
    readDeltaFileFooter limits.file.ipc limits.deltas (input.slice index.span.start index.span.length) =
      .ok index.footer :=
  ⟨index.span.bytes_exact, index.footerRead⟩

/-- The physical coverage check accounts for every footer descriptor. -/
theorem Index.block_order {limits : Limits} {input : KBytes} (index : Index limits input) :
    let blocks := (physicalLayout index.footer).map Prod.snd
    blocks.Perm (index.footer.base :: (index.footer.deltas ++ index.footer.records)) ∧
      blocks.Pairwise (fun earlier later => earlier.endOffset ≤ later.offset) :=
  ⟨Proofs.Formats.Arrow.Dictionary.File.Delta.layout_perm index.footer, index.fits.block_order⟩

/-- The final dictionary concatenates the original decoded base and the
same-ID deltas, in dictionary footer order. -/
theorem Index.dictionary_exact {limits : Limits} {input : KBytes} (index : Index limits input) :
    index.base.descriptor = index.footer.base ∧
    index.deltas.map (·.descriptor) = index.footer.deltas ∧
    ∃ baseValues additions, index.base.Wire baseValues ∧
      UpdateSequence Update.Wire index.deltas additions ∧
      index.dictionary.toList = baseValues ++ additions.flatten :=
  ⟨index.baseDescriptor, index.deltaOrder, Proofs.Formats.Arrow.Dictionary.File.Delta.dictionary_exact index⟩

/-- Every successful indexed read expands its nullable Int32 column
using the concatenation of the original footer-ordered dictionary updates. -/
theorem Index.readBatchAt_exact {limits : Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {batch : Stream.Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.recordIndex.records[n]? = some record ∧
      index.footer.records[n]? = some record.descriptor ∧
      record.block.message.kind = .record ∧
      Stream.MessageWire limits.file input record.descriptor.offset
        (record.descriptor.metadataLength - 8) record.block.message ∧
      record.block.message.bodyLength = record.descriptor.bodyLength ∧
      (∃ column, Stream.ColumnWire input (record.descriptor.offset + record.descriptor.metadataLength)
        record.block.message (Stream.Internal.indexField index.footer.field) column ∧
          batch.indices = column.map Stream.int32?) ∧
      batch.indices.length = record.block.message.metadata.rowCount ∧
      ∃ baseValues additions, index.base.Wire baseValues ∧
        UpdateSequence Update.Wire index.deltas additions ∧
        Stream.referenceExpand (baseValues ++ additions.flatten) batch.indices = some batch.values :=
  Proofs.Formats.Arrow.Dictionary.File.Delta.readBatchAt_exact index read

theorem Index.observe_indexed {limits : Limits} {input : KBytes} (index : Index limits input) :
    (∀ n, n < index.observe.batches.length →
      index.readBatchAt n = .ok index.observe.batches[n]?) ∧
    (index.observe.failure = none → ∀ n, index.readBatchAt n = .ok index.observe.batches[n]?) :=
  index.recordIndex.observe_indexed

theorem Index.observe_failure {limits : Limits} {input : KBytes} (index : Index limits input)
    {error : BatchError} (failed : index.observe.failure = some error) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error error ∧
      ∃ descriptor, index.footer.records[n]? = some descriptor ∧ error.offset = descriptor.offset :=
  index.recordIndex.observe_failure failed

end Silmaril.Formats.Arrow.Dictionary.File.Delta
