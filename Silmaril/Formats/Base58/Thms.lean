module

public import Silmaril.Formats.Base58.Defs
import Silmaril.Proofs.Formats.Base58.Exact

public section

namespace Silmaril.Base58

/-- A leading zero byte adds one leading `'1'`. -/
@[simp] theorem encode_zero_cons (bytes : List UInt8) :
    encode (0 :: bytes) = "1" ++ encode bytes :=
  Proofs.Formats.Base58.encode_zero_cons bytes

/-- A leading `'1'` adds one zero byte to a successful decode. -/
@[simp] theorem decode?_one_append (text : String) :
    decode? ("1" ++ text) = (decode? text).map (0 :: ·) :=
  Proofs.Formats.Base58.decode?_one_append text

/-- Decoding recovers every input byte, including leading zero bytes. -/
@[simp] theorem decode?_encode (bytes : List UInt8) : decode? (encode bytes) = some bytes :=
  Proofs.Formats.Base58.decode?_encode bytes

/-- A successful decode identifies exactly the canonical encoder spelling. -/
theorem decode?_eq_some_iff {text : String} {bytes : List UInt8} :
    decode? text = some bytes ↔ encode bytes = text :=
  ⟨Proofs.Formats.Base58.encode_of_decode?, fun h => h ▸ decode?_encode bytes⟩

/-- The strict decoder accepts exactly the encoder's image. -/
theorem accepts_iff {text : String} :
    (decode? text).isSome ↔ ∃ bytes, encode bytes = text := by
  simp only [Option.isSome_iff_exists]
  exact exists_congr fun _ => decode?_eq_some_iff

end Silmaril.Base58
