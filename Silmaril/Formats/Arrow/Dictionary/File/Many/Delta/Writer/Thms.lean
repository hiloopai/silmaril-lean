module

public import Silmaril.Formats.Arrow.Dictionary.File.Many.Delta.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Many.Delta.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Many.Delta.Writer

/-- The public reader recovers the exact full bases, caller-ordered appends,
final dictionaries and record indices. Every indexed observation agrees
with the sequential observation against the final dictionaries. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ (index : Index limits wire) (batches : List Stream.Many.Batch),
      readIndex limits wire = .ok index ∧ index.footer.fields = input.fields ∧
      index.events = input.baseEvents ++ input.appendEvents ∧ index.dictionaries = input.dictionaries ∧
      reference input = some batches ∧ batches.map (fun batch => batch.map (·.indices)) = input.records ∧
      index.observe = ⟨batches, none⟩ ∧ ∀ n, index.readBatchAt n = .ok batches[n]? :=
  Proofs.Formats.Arrow.Dictionary.File.Many.Delta.Writer.emit_roundtrip written

end Silmaril.Formats.Arrow.Dictionary.File.Many.Delta.Writer
