module

public import Silmaril.Encoding.Base32

/-!
# RFC 4648 Base32 and Base32hex profiles

The standard alphabet is `A–Z 2–7`
([§6, Table 3](https://www.rfc-editor.org/rfc/rfc4648.html#section-6)).
The extended-hex alphabet is `0–9 A–V`
([§7, Table 4](https://www.rfc-editor.org/rfc/rfc4648.html#section-7)).
All profiles use uppercase ASCII letters and reject lowercase, whitespace (including line
feeds), and other non-alphabet characters apart from the specified `=` suffix
([§§3.1–3.3](https://www.rfc-editor.org/rfc/rfc4648.html#section-3)).

Each full five-byte group produces eight digits. A final group of one through four bytes
produces 2, 4, 5 or 7 digits, respectively. The unused low 2, 4, 1 or 3 bits of its last
digit must be zero ([§3.5](https://www.rfc-editor.org/rfc/rfc4648.html#section-3.5)).
Padded profiles require exactly 6, 4, 3 or 1 trailing `=` characters for those groups.
Empty inputs and complete groups require zero `=` characters. Unpadded profiles reject every
`=` and apply when the referring specification permits omission of padding
([§3.2](https://www.rfc-editor.org/rfc/rfc4648.html#section-3.2)).
-/

@[expose] public section

namespace Silmaril.Base32

/-- A canonical alphabet and padding convention for RFC 4648 §6 or §7. -/
inductive Profile where
  | standardPadded
  | standardUnpadded
  | hexPadded
  | hexUnpadded

namespace Profile

/-- The alphabet used by this profile. -/
def alphabet : Profile → Alphabet
  | .standardPadded | .standardUnpadded => .std
  | .hexPadded | .hexUnpadded => .hex

/-- Whether the final partial group requires the complete `=` suffix. -/
def padded : Profile → Bool
  | .standardPadded | .hexPadded => true
  | .standardUnpadded | .hexUnpadded => false

/-- Encode bytes in the selected canonical profile without line wrapping. -/
def encode (profile : Profile) (bytes : List UInt8) : String :=
  Base32.encode profile.alphabet profile.padded bytes

/-- Decode a canonical spelling in the selected profile. Digits must come from the profile's
alphabet, with a valid count, zero unused bits and exactly the padding the profile requires. -/
def decode? (profile : Profile) (text : String) : Option (List UInt8) :=
  Base32.decode? profile.alphabet profile.padded text

end Profile

/-- Compatibility decoding in one explicit alphabet. Accepts the complete `=` suffix or its
complete omission. Other checks are strict. A padded spelling always has a multiple of eight
characters, and an unpadded spelling has that length only when it has no partial group. -/
def decodeOptionalPadding? (alphabet : Alphabet) (text : String) : Option (List UInt8) :=
  if text.length % 8 = 0 then Base32.decode? alphabet true text
  else Base32.decode? alphabet false text

end Silmaril.Base32
