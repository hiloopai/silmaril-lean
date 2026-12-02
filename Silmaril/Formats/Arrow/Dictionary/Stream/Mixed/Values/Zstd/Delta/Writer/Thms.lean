module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Thms
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer

open Values.Delta.Writer (Input Step Follows)
open Values.Writer (observeBase)
open Values.Zstd.Writer (Policy)

/-- Readback through EOS preserves schema and compression signaling, base order,
each exact update, and every original slot. The reader witness connects the
expanded values to the original wire spans and the active dictionary per ID. -/
theorem emit_roundtrip {limits : Limits} {policy : Policy} {input : Input} {wire : KBytes}
    (written : emit limits policy input = .ok wire) :
    ∃ bases events, bases.Perm (input.bases.map observeBase) ∧ bases.map Prod.fst = input.baseOrder ∧
      Follows input.steps events ∧
      Stream.Internal.openWith (Values.Zstd.Internal.readNormalizedSchema limits.zstd.body.schemaNameBytes)
        limits.zstd.typed.stream wire = .ok (Values.Compressed.Writer.schemaSize input.fields, (true, input.fields)) ∧
      Values.Zstd.Delta.read limits wire = .ok ⟨input.fields, bases, events, .eos (wire.len - 8)⟩ ∧
      TraceWire limits wire ⟨input.fields, bases, events, .eos (wire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer.emit_roundtrip written

/-- Extending a successfully written stream preserves its earlier observations. -/
theorem emit_prefix {limits : Limits} {policy : Policy} {input : Input} {suffix : List Step} {earlyWire laterWire : KBytes}
    (short : emit limits policy input = .ok earlyWire)
    (long : emit limits policy { input with steps := input.steps ++ suffix } = .ok laterWire) :
    ∃ bases earlier extra,
      Values.Zstd.Delta.read limits earlyWire =
        .ok ⟨input.fields, bases, earlier, .eos (earlyWire.len - 8)⟩ ∧
      Values.Zstd.Delta.read limits laterWire =
        .ok ⟨input.fields, bases, earlier ++ extra, .eos (laterWire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer.emit_prefix short long

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer
