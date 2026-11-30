module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Two.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Two.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Two.Writer

/-- Either base-frame order recovers the exact fields, bases and ordered
batches under the public reader. The typed batches consist of the supplied
indices and their reference expansion against the respective bases. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ batches, reference input.bases input.records = some batches ∧
      Two.read limits wire = .ok
        ⟨input.fields, (some input.bases.1, some input.bases.2), batches, .eos (wire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Two.Writer.emit_roundtrip written

end Silmaril.Formats.Arrow.Dictionary.Stream.Two.Writer
