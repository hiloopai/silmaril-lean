module

public import Silmaril.Formats.Arrow.Dictionary.File.Many.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Many.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Many.Writer

/-- The public indexed reader recovers every supplied base in schema order
and every record at its original ordinal. The ordered observation agrees
with nullable expansion against the caller's paired bases. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ (index : Index limits wire) (batches : List Stream.Many.Batch),
      readIndex limits wire = .ok index ∧
      index.footer.fields = input.fields ∧ index.bases = input.bases ∧
      reference input = some batches ∧ index.observe = ⟨batches, none⟩ ∧
      ∀ n, index.readBatchAt n = .ok batches[n]? :=
  Proofs.Formats.Arrow.Dictionary.File.Many.Writer.emit_roundtrip written

end Silmaril.Formats.Arrow.Dictionary.File.Many.Writer
