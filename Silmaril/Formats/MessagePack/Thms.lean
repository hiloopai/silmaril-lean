module

public import Silmaril.Formats.MessagePack.Defs
import Silmaril.Proofs.Formats.MessagePack.Timestamp

@[expose] public section

namespace Silmaril.Formats.MessagePack

/-- Every normalized timestamp round trips through the complete wire codec. -/
theorem decode_encode (value : Timestamp) : decode (encode value) = .ok value :=
  Proofs.Formats.MessagePack.decode_encode value

/-- The chosen width represents the value and has the least frame size among widths that fit. -/
theorem canonicalWidth_spec (value : Timestamp) :
    value.Fits (canonicalWidth value) ∧ ∀ width, value.Fits width →
      (canonicalWidth value).wireBytes ≤ width.wireBytes :=
  Proofs.Formats.MessagePack.canonicalWidth_spec value

/-- The encoder emits precisely the chosen width's shortest frame size. -/
theorem encode_length (value : Timestamp) :
    (encode value).length = (canonicalWidth value).wireBytes :=
  Proofs.Formats.MessagePack.encode_length value

/-- The canonical encoding is at least as short as every accepted frame for the same value. -/
theorem encode_length_le_of_decode {bytes : List UInt8} {value : Timestamp}
    (h : decode bytes = .ok value) : (encode value).length ≤ bytes.length :=
  Proofs.Formats.MessagePack.encode_length_le_of_decode h

end Silmaril.Formats.MessagePack
