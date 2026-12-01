module

public import Silmaril.Formats.JsonNumbers.Token.Thms
public import Silmaril.Formats.JsonNumbers.Thms

/-!
# Cookbook Recipe 3: RFC 8259 JSON Number-Token CST

Demonstrates:
1. Whole-token RFC 8259 number parsing (`Token.parse?`) returning a lossless CST.
2. Source spelling preservation (`render_parse`, `parse_render`, `render_injective`) vs.
   exact rational denotation (`denote_parse`), where distinct CSTs share the same `ℚ` value.
3. Unexpanded `Token.toDecimal` lowering for huge exponents before evaluating `denote : ℚ`.
4. Compatibility theorem (`Token.parse_isSome_iff_decimal`) with `JsonWire`'s internal
   decimal lexer (`JsonWire.Internal.decimal?` is theorem context, not a consumer API),
   plus lexical vs. value-based JSON numeric subsets.
5. Negative regressions rejecting whitespace, delimiters, leading integer zeros (`01`, `-00.5`),
   `+1`, and `NaN`/`Infinity`.

Run:
```sh
lake build --wfail +Silmaril.Formats.Cookbook.JsonNumberCst
```
-/

namespace Silmaril.Formats.Cookbook.JsonNumberCst

open Silmaril.Formats.JsonNumbers (Token Exponent ExponentMarker ExponentSign)

private def utf8Bytes (s : String) : List UInt8 := s.toUTF8.toList
private def parseStr (s : String) : Option Token := Token.parse? (utf8Bytes s)

/-! ## 1. Lossless CST parsing and byte-for-byte rendering -/

-- Positive: every syntactic component survives (sign, integer, fraction trailing zeros,
-- and exponent marker case, sign, and leading zeros).
example :
    (parseStr "-0.50E+002").map Token.negative = some true ∧
    (parseStr "-0.50E+002").map (fun t => t.integer.val) = some (utf8Bytes "0") ∧
    (parseStr "-0.50E+002").bind (fun t => t.fraction.map Subtype.val) = some (utf8Bytes "50") ∧
    ((parseStr "-0.50E+002").bind Token.exponent).map Exponent.marker = some .upper ∧
    ((parseStr "-0.50E+002").bind Token.exponent).map Exponent.sign = some .plus ∧
    ((parseStr "-0.50E+002").bind Token.exponent).map (fun e => e.digits.val) =
      some (utf8Bytes "002") := by decide +kernel

-- Positive: rendering recovers the exact input bytes.
example : (parseStr "-0.50E+002").map Token.render = some (utf8Bytes "-0.50E+002") := by
  decide +kernel

-- General theorem: any successful parse preserves both exact bytes and exact rational denotation.
example {bs : List UInt8} {t : Token} (h : Token.parse? bs = some t) :
    t.render = bs ∧ t.denote = Silmaril.Formats.JsonNumbers.value bs ∧
      bs ∈ Silmaril.Formats.JsonNumbers.rfc :=
  ⟨Token.render_parse h, Token.denote_parse h,
    Token.parse_isSome_iff.mp (Option.isSome_of_eq_some h)⟩

/-! ## 2. Raw CST spelling vs. exact rational meaning vs. unexpanded `Decimal` -/

-- Distinct source spellings produce distinct CSTs (`render_injective`),
-- while `denote` identifies their exact rational values.
example :
    parseStr "1" ≠ parseStr "1.0e0" ∧
    (parseStr "1").map Token.denote = some (1 : ℚ) ∧
    (parseStr "1.0e0").map Token.denote = some (1 : ℚ) ∧
    parseStr "0" ≠ parseStr "-0" ∧
    (parseStr "-0").map Token.render = some (utf8Bytes "-0") ∧
    (parseStr "0").map Token.denote = some (0 : ℚ) ∧
    (parseStr "-0").map Token.denote = some (0 : ℚ) ∧
    (parseStr "-0.50E+002").map Token.denote = some (-50 : ℚ) := by decide +kernel

-- `toDecimal` preserves huge exponents without expanding `10^e`, so resource-bounded
-- consumers can inspect exponent magnitude before computing `denote : ℚ`.
example : (parseStr "1e99999999999999999999").map Token.toDecimal =
    some ⟨false, 1, 99999999999999999999⟩ := by decide +kernel

/-! ## 3. Lexer compatibility theorem context and lexical vs. semantic integer subsets -/

-- Theorem context: on UTF-8 encodings, `Token.parse?` agrees with `JsonWire`'s internal
-- decimal lexer (`JsonWire.Internal.decimal?` is an internal reference, not a consumer API;
-- consumers call `Token.parse?` for number tokens or `JsonWire.parse?` for JSON texts).
example (cs : List Char) :
    (Token.parse? (Silmaril.Formats.Utf8.encode cs)).isSome ↔
      (Silmaril.Formats.JsonWire.Internal.decimal? .rfc8259 cs).isSome :=
  Token.parse_isSome_iff_decimal

-- Lexical integer form (`integerToken`) is strictly narrower than exact integral value
-- (`integralNumber`): `"1.0"` has exact value `1`, is accepted by `Token.parse?`, and
-- lies in `integralNumber`, yet is NOT an `integerToken`.
example :
    utf8Bytes "1.0" ∈ Silmaril.Formats.JsonNumbers.integralNumber ∧
    utf8Bytes "1.0" ∉ Silmaril.Formats.JsonNumbers.integerToken ∧
    (parseStr "1.0").map Token.denote = some (1 : ℚ) := by decide +kernel

/-! ## 4. Negative regressions (whole-token RFC 8259 contract) -/

-- Rejects surrounding whitespace, trailing delimiters, leading integer zeros (`01`, `-00.5`),
-- leading `+`, incomplete fractions/exponents, non-ASCII digits, and non-finite literals.
example :
    ["", " 1", "1 ", "1,", "[1]", "01", "-00.5", "+1", ".5", "1.",
     "1e", "1e+", "1e-", "1e2x", "１", "NaN", "Infinity", "-Infinity"].all
      (fun s => (parseStr s).isNone) = true := by decide +kernel

end Silmaril.Formats.Cookbook.JsonNumberCst
