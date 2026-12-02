module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Thms
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer

open Values.Replacement.Writer (Input Follows Step)
open Values.Writer (observeBase)
open Zstd.Writer (Policy)

/-- Successful emission stores a certificate from the public reader. -/
theorem emit_readback {limits : Limits} {policy : Policy} {input : Input} {wire : KBytes}
    (written : emit limits policy input = .ok wire) : Internal.Readback limits input wire :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer.emit_readback written

/-- Recover both features, the exact typed bases and events, and every
original optional slot through EOS. The public wire witness relates the
original buffers and expanded slots to the active per-ID generation. -/
theorem emit_roundtrip {limits : Limits} {policy : Policy} {input : Input} {wire : KBytes}
    (written : emit limits policy input = .ok wire) :
    ∃ bases events, bases.Perm (input.bases.map observeBase) ∧ bases.map Prod.fst = input.baseOrder ∧
      Follows input.steps events ∧
      Replacement.read limits wire = .ok ⟨true, true, input.fields, bases, events, .eos (wire.len - 8)⟩ ∧
      TraceWire limits wire ⟨true, true, input.fields, bases, events, .eos (wire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer.emit_roundtrip written

/-- Later successful steps preserve every earlier event and expanded batch,
even if the two writes select different buffer policies. -/
theorem emit_prefix {limits : Limits} {earlyPolicy laterPolicy : Policy} {input : Input} {suffix : List Step}
    {earlyWire laterWire : KBytes}
    (short : emit limits earlyPolicy input = .ok earlyWire)
    (long : emit limits laterPolicy { input with steps := input.steps ++ suffix } = .ok laterWire) :
    ∃ bases earlier extra,
      Replacement.read limits earlyWire =
        .ok ⟨true, true, input.fields, bases, earlier, .eos (earlyWire.len - 8)⟩ ∧
      Replacement.read limits laterWire =
        .ok ⟨true, true, input.fields, bases, earlier ++ extra, .eos (laterWire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer.emit_prefix short long

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer
