module

public import Silmaril.Encoding.Base64

/-! # RFC 4648 Base64 profiles -/

@[expose] public section

namespace Silmaril.Base64

/-- The RFC 4648 §4 and §5 alphabets with an explicit padding convention.
Use an unpadded profile when the referring specification allows omitted padding (§3.2). -/
inductive Profile where
  | standardPadded
  | standardUnpadded
  | urlPadded
  | urlUnpadded

namespace Profile

/-- The alphabet for this profile. -/
def alphabet : Profile → Alphabet
  | .standardPadded | .standardUnpadded => .std
  | .urlPadded | .urlUnpadded => .url

/-- Whether a partial final group requires `=` padding. -/
def padded : Profile → Bool
  | .standardPadded | .urlPadded => true
  | .standardUnpadded | .urlUnpadded => false

/-- Encode bytes using the profile's alphabet and padding, without line feeds. -/
def encode (profile : Profile) (bytes : List UInt8) : String :=
  Base64.encode profile.alphabet profile.padded bytes

/-- Decode a canonical spelling for the profile. `none` reports invalid length,
padding, alphabet or unused bits. Whitespace is outside both alphabets. -/
def decode? (profile : Profile) (text : String) : Option (List UInt8) :=
  Base64.decode? profile.alphabet profile.padded text

end Profile

/-- Compatibility decoding with a single explicit alphabet and either complete
padding or omitted padding. Complete encoded groups always occupy four characters.
Alphabet validation and zero unused bits are still required. -/
def decodeOptionalPadding? (alphabet : Alphabet) (text : String) : Option (List UInt8) :=
  if text.length % 4 = 0 then Base64.decode? alphabet true text
  else Base64.decode? alphabet false text

end Silmaril.Base64
