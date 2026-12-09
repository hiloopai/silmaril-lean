module

public import Silmaril.Formats.JsonNumbers.Token.Defs
public import Silmaril.Numeric.Ieee754.SignedRationalRounding

/-! # RFC 8259 number tokens rounded to binary64

The reference conversion rounds the exact rational magnitude once, to nearest
with ties to even, and preserves the token sign. Overflow yields signed
infinity. Tiny magnitudes round to subnormals or signed zero, with the midpoint
between zero and the least positive subnormal rounding to zero. The result is
the binary64 interchange bits. Exception flags are outside this API.

The input domain is one complete RFC 8259 §6 number lexeme. Whitespace and
delimiters belong to the enclosing JSON parser. There is no coefficient or
exponent bound. Evaluating the exact denotation can expand large powers of ten,
so callers with a resource budget can inspect `Token.toDecimal` before rounding.
-/

@[expose] public section

namespace Silmaril.Formats.JsonNumbers

/-- Round a checked token's exact magnitude, retaining the lexical sign even at zero. -/
def Token.roundBinary64 (t : Token) : UInt64 :=
  Numeric.Ieee754.RationalRounding.roundSigned t.negative |t.denote|

/-- Consume the whole lexeme and round it to binary64. `none` signals invalid syntax. -/
def parseBinary64? (bs : List UInt8) : Option UInt64 :=
  (Token.parse? bs).map Token.roundBinary64

end Silmaril.Formats.JsonNumbers

end
