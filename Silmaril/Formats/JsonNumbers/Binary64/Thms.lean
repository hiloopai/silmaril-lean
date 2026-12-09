module

public import Silmaril.Formats.JsonNumbers.Binary64.Defs
import Silmaril.Proofs.Formats.JsonNumbers.Binary64.Correctness

/-! # Acceptance and rounding laws for RFC 8259 number lexemes -/

@[expose] public section

namespace Silmaril.Formats.JsonNumbers

open Numeric.Ieee754 Numeric.Ieee754.Binary64Signs Numeric.Ieee754.RationalRounding

/-- Conversion succeeds exactly on the RFC number language, including inputs that overflow. -/
theorem parseBinary64?_isSome_iff {bs : List UInt8} : (parseBinary64? bs).isSome ↔ bs ∈ rfc := by
  rw [parseBinary64?, Option.isSome_map]
  exact Token.parse_isSome_iff

/-- On every accepted lexeme, the result is the reference conversion of the RFC
byte denotation, with the sign read from the lexeme. -/
theorem parseBinary64?_of_mem_rfc {bs : List UInt8} (valid : bs ∈ rfc) :
    parseBinary64? bs = some (roundSigned (bs.head? == some 0x2D) |value bs|) :=
  Silmaril.Proofs.Formats.JsonNumbers.Binary64.parseBinary64?_of_mem_rfc valid

/-- The output sign matches the token sign for every magnitude. -/
theorem Token.roundBinary64_sign (t : Token) : (F64.ofBits t.roundBinary64).signBit = t.negative :=
  signBit_roundSigned t.negative |t.denote|

/-- A token denoting zero rounds to the zero encoding with its lexical sign. -/
theorem Token.roundBinary64_zero (t : Token) (zero : t.denote = 0) :
    t.roundBinary64 = if t.negative then 0x8000000000000000 else 0 := by
  simp [Token.roundBinary64, zero, roundSigned_zero]

/-- Below the overflow threshold the result has finite magnitude and satisfies
the reference nearest-even law, including the zero and subnormal candidates. -/
theorem Token.roundBinary64_nearestEven (t : Token) (below : |t.denote| < overflowThreshold) :
    (magnitudeBits t.roundBinary64).toNat < limit ∧
      AdjacentRounding.NearestEven magnitude |t.denote| (magnitudeBits t.roundBinary64).toNat :=
  roundSigned_nearestEven t.negative |t.denote| (abs_nonneg _) below

/-- At and above the overflow threshold the magnitude is the infinity encoding. -/
theorem Token.roundBinary64_overflow_iff (t : Token) :
    magnitudeBits t.roundBinary64 = 0x7ff0000000000000 ↔ overflowThreshold ≤ |t.denote| := by
  rw [Token.roundBinary64, magnitudeBits_roundSigned]
  exact roundPositive_overflow_iff _ (abs_nonneg _)

end Silmaril.Formats.JsonNumbers

end
