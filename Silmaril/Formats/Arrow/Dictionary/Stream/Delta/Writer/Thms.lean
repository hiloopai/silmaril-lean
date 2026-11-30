module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Delta.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Writer

/-- Successful output reads back through the append-only reader with the
exact field, base and ordered events, ending at its EOS marker. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ events, reference input.base input.steps = some events ∧
      read limits wire = .ok ⟨input.field, some input.base, events, .eos (wire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Delta.Writer.emit_roundtrip written

/-- Adding successful steps preserves every earlier event and its decoded
batch. In particular, a later append leaves earlier records unchanged. -/
theorem emit_prefix {limits : Limits} {input : Input} {suffix : List Step}
    {earlyWire lateWire : KBytes}
    (short : emit limits input = .ok earlyWire)
    (long : emit limits { input with steps := input.steps ++ suffix } = .ok lateWire) :
    ∃ early late : Trace, read limits earlyWire = .ok early ∧ read limits lateWire = .ok late ∧
      ∃ extra, late.events = early.events ++ extra :=
  Proofs.Formats.Arrow.Dictionary.Stream.Delta.Writer.emit_prefix short long

end Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Writer
