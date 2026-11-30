module

public import Silmaril.Formats.Arrow.Dictionary.File.Many.Delta.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Many.Delta.Readback
import Silmaril.Formats.Arrow.Dictionary.File.Many.Thms
import Silmaril.Formats.Arrow.FileReader.Thms

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Many.Delta

theorem Index.footer_exact {limits : Limits} {input : KBytes} (index : Index limits input) :
    (input.slice index.span.start index.span.length).toList =
      (input.toList.drop index.span.start).take index.span.length ∧
    readManyFileFooterWith limits.many.file.ipc limits.deltas
      (input.slice index.span.start index.span.length) = .ok index.footer :=
  ⟨index.span.bytes_exact, index.footerRead⟩

theorem Index.block_order {limits : Limits} {input : KBytes} (index : Index limits input) :
    List.Pairwise (fun earlier later : FileBlock => earlier.endOffset ≤ later.offset)
      ((Many.physicalLayout index.footer).map Prod.snd) :=
  index.layout.fits.block_order

/-- Only the named ID's footer subsequence contributes to its final dictionary. -/
theorem replay_lookup (events : List Update) (id : Int) :
    (replay events).lookup id = (events.filter (·.id == id)).foldl applyToId none :=
  Proofs.Formats.Arrow.Dictionary.File.Many.Delta.replay_lookup events id

theorem Index.final_lookup {limits : Limits} {input : KBytes} (index : Index limits input) (id : Int) :
    index.dictionaries.lookup id = (index.events.filter (·.id == id)).foldl applyToId none := by
  rw [index.final, replay_lookup]

/-- An update at a dictionary footer ordinal is the original typed
dictionary message and body at that descriptor. -/
theorem Index.update_exact {limits : Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {event : Update} (selected : index.events[n]? = some event) :
    ∃ block, index.updates[n]? = some block ∧
      index.footer.dictionaries[n]? = some block.descriptor ∧ block.Wire event :=
  Proofs.Formats.Arrow.Dictionary.File.Many.Delta.update_exact index selected

/-- The selected record comes from its footer descriptor and uses the
dictionary footer fold, including deltas physically after this record. -/
theorem Index.readBatchAt_exact {limits : Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {batch : Stream.Many.Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.recordIndex.records[n]? = some record ∧ index.footer.records[n]? = some record.descriptor ∧
      Stream.MessageWire (Many.narrow limits.many index.footer.fields.length) input record.descriptor.offset
        (record.descriptor.metadataLength - 8) record.block.message ∧
      record.block.message.bodyLength = record.descriptor.bodyLength ∧
      record.block.message.kind = .record ∧
      Stream.Many.RecordWire input (record.descriptor.offset + record.descriptor.metadataLength)
        index.footer.fields (replay index.events) record.block.message batch := by
  rw [← index.final]
  exact index.recordIndex.readBatchAt_exact read

theorem Index.observe_indexed {limits : Limits} {input : KBytes} (index : Index limits input) :
    (∀ n, n < index.observe.batches.length → index.readBatchAt n = .ok index.observe.batches[n]?) ∧
    (index.observe.failure = none → ∀ n, index.readBatchAt n = .ok index.observe.batches[n]?) :=
  index.recordIndex.observe_indexed

theorem Index.observe_failure {limits : Limits} {input : KBytes} (index : Index limits input)
    {error : Many.BatchError} (failed : index.observe.failure = some error) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error error ∧
      ∃ descriptor, index.footer.records[n]? = some descriptor ∧ error.offset = descriptor.offset :=
  index.recordIndex.observe_failure failed

end Silmaril.Formats.Arrow.Dictionary.File.Many.Delta
