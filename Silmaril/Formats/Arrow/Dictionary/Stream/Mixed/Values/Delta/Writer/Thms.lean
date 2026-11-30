module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer

open Values.Writer (observeBase)

/-- The public reader recovers the schema, ordered typed bases, exact updates
and original record slots, with each typed batch witnessed at its frame. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ bases events, bases.Perm (input.bases.map observeBase) ∧ bases.map Prod.fst = input.baseOrder ∧
      Follows input.steps events ∧
      Delta.read limits wire = .ok ⟨input.fields, bases, events, .eos (wire.len - 8)⟩ ∧
      TraceWire limits wire ⟨input.fields, bases, events, .eos (wire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.emit_roundtrip written

/-- Extending the steps preserves all earlier typed record observations. -/
theorem emit_prefix {limits : Limits} {input : Input} {suffix : List Step} {earlyWire laterWire : KBytes}
    (short : emit limits input = .ok earlyWire)
    (long : emit limits { input with steps := input.steps ++ suffix } = .ok laterWire) :
    ∃ bases earlier extra,
      Delta.read limits earlyWire = .ok ⟨input.fields, bases, earlier, .eos (earlyWire.len - 8)⟩ ∧
      Delta.read limits laterWire =
        .ok ⟨input.fields, bases, earlier ++ extra, .eos (laterWire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.emit_prefix short long

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer
