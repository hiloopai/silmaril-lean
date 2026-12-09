module

public import Silmaril.Formats.Feather.V1.Plain.Defs
import Silmaril.Proofs.Formats.Feather.V1.Plain

public section

namespace Silmaril.Formats.Feather.V1.Plain

open Silmaril

/-- A successful check yields the whole-file relation for its observation. -/
theorem readPlain_sound {input : KBytes} {framing : LegacyFraming input}
    {observation : V2.FlatTable} (read : readPlain framing = .ok observation) :
    ∃ table columns, Wire framing table columns observation :=
  Proofs.Formats.Feather.V1.Plain.readPlain_sound read

end Silmaril.Formats.Feather.V1.Plain
