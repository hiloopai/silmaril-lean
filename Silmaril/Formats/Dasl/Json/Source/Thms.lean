module

public import Silmaril.Formats.Dasl.Json.Source.Defs
import Silmaril.Proofs.Formats.Dasl.Json.Source.Bytes

public section

namespace Silmaril.Formats.Dasl.Json.Source

/-- Local packed comparison fixes the exact source bytes of a token or layout fragment. -/
theorem textAt_bytes {source : KBytes} {start : Nat} {text : String}
    (wf : source.wf = true) (checked : TextAt source start text) :
    (source.toList.drop start).take text.utf8ByteSize = text.toUTF8.data.toList :=
  Proofs.Formats.Dasl.Json.Source.textAt_bytes wf checked

/-- Reuse checks on the layout spelling with a fresh comparison at this source offset. -/
theorem AtLayout.ofTokenChecks {source : KBytes} {mode : Mode} {kind : Layout} {text : String}
    {start width packed : Nat} (token : TokenChecks mode kind text width packed)
    (bytes : source.readLE start width = some packed) : AtLayout source mode kind start (start + width) := by
  rcases token with ⟨rfl, rfl, accepted⟩
  exact .checked text bytes accepted

end Silmaril.Formats.Dasl.Json.Source
