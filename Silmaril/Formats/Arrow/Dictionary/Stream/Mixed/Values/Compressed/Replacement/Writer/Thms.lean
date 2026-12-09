module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Writer

open Values.Replacement.Writer (Input Follows Step)
open Values.Writer (observeBase)

variable {ε κ : Type} [DecidableEq κ] {profile : Profile ε κ} {input : Input}

theorem emit_readback {assemble : Assemble ε} {wire : KBytes}
    (written : emit profile assemble input = .ok wire) : Readback profile input wire :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Writer.emit_readback written

theorem emit_roundtrip {assemble : Assemble ε} {wire : KBytes} {Wire : KBytes → Trace κ → Prop}
    (sound : ∀ {input trace}, profile.read input = .ok trace → Wire input trace)
    (written : emit profile assemble input = .ok wire) :
    ∃ bases events, bases.Perm (input.bases.map observeBase) ∧ bases.map Prod.fst = input.baseOrder ∧
      Follows input.steps events ∧
      profile.read wire =
        .ok ⟨true, true, input.fields, bases, events, .eos (wire.len - 8)⟩ ∧
      Wire wire ⟨true, true, input.fields, bases, events, .eos (wire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Writer.emit_roundtrip sound written

theorem emit_prefix {early later : Assemble ε} {suffix : List Step}
    {earlyWire laterWire : KBytes}
    (short : emit profile early input = .ok earlyWire)
    (long : emit profile later { input with steps := input.steps ++ suffix } = .ok laterWire) :
    ∃ bases earlier extra,
      profile.read earlyWire =
        .ok ⟨true, true, input.fields, bases, earlier, .eos (earlyWire.len - 8)⟩ ∧
      profile.read laterWire =
        .ok ⟨true, true, input.fields, bases, earlier ++ extra, .eos (laterWire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Writer.emit_prefix short long

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Writer
