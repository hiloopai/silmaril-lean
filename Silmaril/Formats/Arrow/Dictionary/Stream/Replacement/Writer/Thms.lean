module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Replacement.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Writer

/-- Successful output recovers the supplied base, exact updates, and typed
records with the generation and dictionary active at each frame. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ events, reference 0 input.base input.steps = some events ∧
      read limits wire = .ok ⟨input.field, some input.base, events, .eos (wire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Replacement.Writer.emit_roundtrip written

/-- A successful extension preserves every earlier event and typed batch,
including when a later step replaces the dictionary. -/
theorem emit_prefix {limits : Limits} {input : Input} {suffix : List Step}
    {earlyWire lateWire : KBytes}
    (short : emit limits input = .ok earlyWire)
    (long : emit limits { input with steps := input.steps ++ suffix } = .ok lateWire) :
    ∃ early late : Trace, read limits earlyWire = .ok early ∧ read limits lateWire = .ok late ∧
      ∃ extra, late.events = early.events ++ extra :=
  Proofs.Formats.Arrow.Dictionary.Stream.Replacement.Writer.emit_prefix short long

end Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Writer
