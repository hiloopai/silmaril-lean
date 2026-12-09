module

public import Silmaril.Formats.Base32.Defs
import Silmaril.Proofs.Formats.Base32.OptionalPadding

public section

namespace Silmaril.Base32

/-- Decoding succeeds exactly on the canonical spelling of the given bytes. -/
theorem Profile.decode?_eq_some_iff (profile : Profile) {text : String} {bytes : List UInt8} :
    profile.decode? text = some bytes ↔ profile.encode bytes = text :=
  Base32.decode?_eq_some_iff profile.alphabet

/-- Every byte list round-trips in the selected profile. -/
@[simp] theorem Profile.decode?_encode (profile : Profile) (bytes : List UInt8) :
    profile.decode? (profile.encode bytes) = some bytes :=
  Base32.decode?_encode profile.alphabet profile.padded bytes

/-- The compatibility decoder accepts exactly the padded and unpadded spellings of each
byte list in the chosen alphabet. -/
theorem decodeOptionalPadding?_eq_some_iff (alphabet : Alphabet) {text : String}
    {bytes : List UInt8} :
    decodeOptionalPadding? alphabet text = some bytes ↔
      encode alphabet true bytes = text ∨ encode alphabet false bytes = text :=
  Proofs.Formats.Base32.decodeOptionalPadding?_eq_some_iff alphabet

/-- Every canonical profile's output round-trips through compatibility decoding. -/
@[simp] theorem Profile.decodeOptionalPadding?_encode (profile : Profile) (bytes : List UInt8) :
    Base32.decodeOptionalPadding? profile.alphabet (profile.encode bytes) = some bytes := by
  apply (Base32.decodeOptionalPadding?_eq_some_iff _).mpr
  cases profile <;> first | exact Or.inl rfl | exact Or.inr rfl

end Silmaril.Base32
