module

public import Silmaril.Formats.JsonNumbers.Token.Defs
public import Silmaril.Formats.JsonWire.Lexer.Defs
import Silmaril.Proofs.Formats.JsonNumbers.Token.Correctness

/-! # The RFC 8259 number token parser and renderer -/

@[expose] public section

namespace Silmaril.Formats.JsonNumbers.Token

/-- The integer field check decides the RFC `int` rule. -/
theorem integerB_iff {bs : List UInt8} :
    integerB bs = true ↔ bs ∈ JsonBytes.int.matches' :=
  Silmaril.Proofs.Formats.JsonNumbers.Token.integerB_iff

/-- The digit field check decides the RFC `1*DIGIT` rule. -/
theorem digitsB_iff {bs : List UInt8} :
    digitsB bs = true ↔ bs ∈ JsonBytes.digits.matches' :=
  Silmaril.Proofs.Formats.JsonNumbers.Token.digitsB_iff

/-- Every checked CST renders an RFC number token. -/
theorem render_mem_rfc (t : Token) : t.render ∈ rfc :=
  Silmaril.Proofs.Formats.JsonNumbers.Token.render_mem_rfc t

/-- Rendering a parsed token recovers the input byte for byte. -/
theorem render_parse {bs : List UInt8} {t : Token} (h : parse? bs = some t) : t.render = bs :=
  Silmaril.Proofs.Formats.JsonNumbers.Token.render_parse h

/-- Parsing a rendered token recovers every CST field. -/
theorem parse_render (t : Token) : parse? t.render = some t :=
  Silmaril.Proofs.Formats.JsonNumbers.Token.parse_render t

/-- The whole-token parser accepts exactly `JsonBytes.number.matches'`. -/
theorem parse_isSome_iff {bs : List UInt8} : (parse? bs).isSome ↔ bs ∈ rfc :=
  Silmaril.Proofs.Formats.JsonNumbers.Token.parse_isSome_iff

/-- Each accepted byte list has a unique checked CST. -/
theorem render_injective : Function.Injective render := by
  intro a b h
  simpa only [parse_render, Option.some.injEq] using congrArg parse? h

/-- CST lowering followed by rational interpretation agrees with the existing byte semantics. -/
theorem denote_render (t : Token) : t.denote = value t.render :=
  Silmaril.Proofs.Formats.JsonNumbers.Token.denote_render t

/-- A successful parse preserves the exact denotation of the source bytes. -/
theorem denote_parse {bs : List UInt8} {t : Token} (h : parse? bs = some t) : t.denote = value bs :=
  (denote_render t).trans (congrArg value (render_parse h))

/-- On UTF-8 encodings, token acceptance agrees with the RFC numeric lexer hook. -/
theorem parse_isSome_iff_decimal {cs : List Char} :
    (parse? (Utf8.encode cs)).isSome ↔ (JsonWire.Internal.decimal? .rfc8259 cs).isSome :=
  Silmaril.Proofs.Formats.JsonNumbers.Token.parse_isSome_iff_decimal

end Silmaril.Formats.JsonNumbers.Token

end
