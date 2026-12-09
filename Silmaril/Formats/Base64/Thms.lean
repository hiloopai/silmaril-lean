module

public import Silmaril.Formats.Base64.Defs
import Silmaril.Proofs.Formats.Base64.OptionalPadding

public section

namespace Silmaril.Base64

/-- Exact acceptance for the selected alphabet and padding convention. -/
theorem Profile.decode?_eq_some_iff (profile : Profile) {text : String} {bytes : List UInt8} :
    profile.decode? text = some bytes ↔ profile.encode bytes = text :=
  Base64.decode?_eq_some_iff profile.alphabet

/-- Decoding an encoded value recovers the original bytes in every profile. -/
@[simp] theorem Profile.decode?_encode (profile : Profile) (bytes : List UInt8) :
    profile.decode? (profile.encode bytes) = some bytes :=
  (profile.decode?_eq_some_iff).mpr rfl

/-- Compatibility decoding accepts exactly the two canonical padding spellings for each value. -/
theorem decodeOptionalPadding?_eq_some_iff (alphabet : Alphabet) {text : String}
    {bytes : List UInt8} :
    decodeOptionalPadding? alphabet text = some bytes ↔
      encode alphabet true bytes = text ∨ encode alphabet false bytes = text :=
  Proofs.Formats.Base64.decodeOptionalPadding?_eq_some_iff alphabet

end Silmaril.Base64
