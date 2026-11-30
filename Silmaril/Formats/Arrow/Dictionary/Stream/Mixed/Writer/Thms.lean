module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Writer

/-- The checked reader recovers the supplied bases in the requested order,
the original tagged columns, the reference typed batches and exact EOS. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ bases batches, bases.Perm input.bases ∧ bases.map Prod.fst = input.baseOrder ∧
      reference input = some batches ∧ batches.map (List.map originalColumn) = input.records ∧
      Mixed.read limits wire = .ok ⟨input.fields, bases, batches, .eos (wire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Writer.emit_roundtrip written

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Writer
