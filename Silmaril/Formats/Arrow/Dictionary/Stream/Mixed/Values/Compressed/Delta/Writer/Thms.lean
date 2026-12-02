module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Writer

open Values.Delta.Writer (Input Step Follows)
open Values.Writer (observeBase)

variable {ε κ : Type} {profile : Profile ε κ}

theorem emit_readback [DecidableEq κ] {assemble : Assemble ε} {input : Input} {wire : KBytes}
    (written : emit profile assemble input = .ok wire) : Readback profile input wire :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Writer.emit_readback written

theorem roundtrip {input : Input} {wire : KBytes} (checked : Readback profile input wire) :
    ∃ bases events, bases.Perm (input.bases.map observeBase) ∧ bases.map Prod.fst = input.baseOrder ∧
      Follows input.steps events ∧
      profile.openSchema wire = .ok (Values.Compressed.Writer.schemaSize input.fields, (true, input.fields)) ∧
      profile.read wire = .ok ⟨input.fields, bases, events, .eos (wire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Writer.roundtrip checked

theorem prefix_readback {input : Input} {suffix : List Step} {earlyWire laterWire : KBytes}
    (short : Readback profile input earlyWire)
    (long : Readback profile { input with steps := input.steps ++ suffix } laterWire) :
    ∃ bases earlier extra,
      profile.read earlyWire = .ok ⟨input.fields, bases, earlier, .eos (earlyWire.len - 8)⟩ ∧
      profile.read laterWire = .ok ⟨input.fields, bases, earlier ++ extra, .eos (laterWire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Writer.prefix_readback short long

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Writer
