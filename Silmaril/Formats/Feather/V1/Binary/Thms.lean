module

public import Silmaril.Formats.Feather.V1.Binary.Defs
import Silmaril.Proofs.Formats.Feather.V1.Binary

public section

namespace Silmaril.Formats.Feather.V1.Binary

open Silmaril Silmaril.Formats.Arrow

/-- A successful check yields the physical relation for its columns. -/
theorem readFile_sound {input : KBytes} {framing : LegacyFraming input}
    {observation : List PhysicalColumn} (read : readFile framing = .ok observation) :
    ∃ table cells, Wire framing table cells observation :=
  Proofs.Formats.Feather.V1.Binary.readFile_sound read

/-- The adapter boundary: a `utf8` cell of the nullable PLAIN profile is the
byte cell at the same offsets, decoded with `String.fromUTF8?`. -/
theorem utf8_adapter {input : KBytes} {array : PrimitiveArray} {start index : Nat}
    (type : array.type = .utf8) :
    Plain.cellAt input array start index =
      (cellAt input array start index).bind fun bytes => (String.fromUTF8? bytes).map .utf8 :=
  Proofs.Formats.Feather.V1.Binary.utf8_adapter type

/-- The `utf8` obligations of the nullable PLAIN profile include the offset
obligations of this layer. -/
theorem offsets_of_utf8 {input : KBytes} {array : PrimitiveArray} {start : Nat}
    (wire : Plain.Utf8Wire input array start) : OffsetsWire input array start :=
  ⟨wire.first, wire.signed, wire.monotone⟩

end Silmaril.Formats.Feather.V1.Binary
