module

public import Silmaril.Formats.Arrow.Dictionary.File.Delta.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Delta.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Delta.Writer

/-- The checked reader recovers each supplied dictionary update in footer
order, and every record expands against their concatenation. Independent
indexed reads agree with the full ordered observation. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ (index : Index limits wire) (batches : List Stream.Batch),
      readIndex limits wire = .ok index ∧
      index.footer.field = input.field ∧ index.dictionary.toList = input.dictionary ∧
      index.base.Wire input.base ∧ UpdateSequence Update.Wire index.deltas input.deltas ∧
      index.observe = ⟨batches, none⟩ ∧ batches.map (·.indices) = input.batches ∧
      (∀ batch ∈ batches, Stream.referenceExpand input.dictionary batch.indices = some batch.values) ∧
      (∀ n, index.readBatchAt n = .ok batches[n]?) :=
  Proofs.Formats.Arrow.Dictionary.File.Delta.Writer.emit_roundtrip written

end Silmaril.Formats.Arrow.Dictionary.File.Delta.Writer
