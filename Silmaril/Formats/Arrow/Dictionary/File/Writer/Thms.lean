module

public import Silmaril.Formats.Arrow.Dictionary.File.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Writer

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
