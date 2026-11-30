module

public import Silmaril.Formats.Arrow.Dictionary.File.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Writer

theorem Internal.expandBatches_exact {dictionary : Stream.DictionaryValues} {ordinal : Nat}
    {inputs : List Stream.Indices} {batches : List Stream.Batch}
    (expanded : expandBatches dictionary.toArray ordinal inputs = .ok batches) :
    batches.map (·.indices) = inputs ∧
      ∀ batch ∈ batches, Stream.referenceExpand dictionary batch.indices = some batch.values :=
  Proofs.Formats.Arrow.Dictionary.File.Writer.expandBatches_exact expanded

/-- Successful output opens through the strict indexed reader with the
declared field, exact dictionary, and the supplied signed index batches
in order. Both the full observation and independent lookups agree with
the nullable dictionary expansion. -/
theorem emit_roundtrip {limits : File.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ (index : File.Index limits wire) (batches : List Stream.Batch),
      File.readIndex limits wire = .ok index ∧
      index.footer.field = input.field ∧ index.dictionary.toList = input.dictionary ∧
      index.observe = ⟨batches, none⟩ ∧ batches.map (·.indices) = input.batches ∧
      (∀ batch ∈ batches, Stream.referenceExpand input.dictionary batch.indices = some batch.values) ∧
      (∀ n, index.readBatchAt n = .ok batches[n]?) :=
  Proofs.Formats.Arrow.Dictionary.File.Writer.emit_roundtrip written

end Silmaril.Formats.Arrow.Dictionary.File.Writer
