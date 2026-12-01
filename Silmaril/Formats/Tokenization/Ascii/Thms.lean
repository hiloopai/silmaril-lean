module

public import Silmaril.Formats.Tokenization.Ascii.Defs
import Silmaril.Proofs.Formats.Tokenization.Ascii.Basic

@[expose] public section
namespace Silmaril.Formats.Tokenization.Ascii

/-- Every ASCII input succeeds, with unchanged Unicode tokens and exact UTF-8 bytes. -/
theorem commutes (s : Text) : ∃ tokens, Commutes s tokens :=
  Silmaril.Proofs.Formats.Tokenization.Ascii.commutes s

/-- Every successful checked execution carries the full triangle witness. -/
theorem commutes_of_checked {s : Text} {tokens : List Token}
    (h : tokenize? s = some tokens) : Commutes s tokens :=
  Silmaril.Proofs.Formats.Tokenization.Ascii.commutes_of_checked h

/-- Each checked token's spelling is exactly its Unicode UTF-8 encoding. -/
theorem Token.utf8_encode (t : Token) : Utf8.encode t.unicode.chars = t.encode :=
  Silmaril.Proofs.Formats.Tokenization.Ascii.token_utf8 t

/-- The adapter preserves every Unicode token and its payload on success. -/
theorem ofUnicode_sound {ts : List SimpleLispToken.Tok} {tokens : List Token}
    (h : ofUnicode? ts = some tokens) : tokens.map Token.unicode = ts :=
  Silmaril.Proofs.Formats.Tokenization.Ascii.ofUnicode_sound h

/-- The checked token spellings use the existing graph/lift semantics. -/
theorem lift_family : lift family = graph (encodeList Token.encode) :=
  lift_graph Token.encode

/-- Literal consumption is exact, including the entire untouched suffix. -/
theorem consume_exact (t : Token) (input rest : Bytes) :
    consume t input = some rest ↔ Postfix (family t) input rest :=
  consumeLiteral_exact Token.encode t

/-- Raw ASCII bytes yield the same token stream certified by the triangle. -/
theorem tokenizeBytes_of_text (s : Text) : tokenizeBytes? s.toBytes = tokenize? s := by
  simp only [tokenizeBytes?, Formats.Ascii.Checked.Text.ofBytes?_toBytes, Option.bind_some]

/-- Exact consumption follows the same byte triangle, for any suffix. -/
theorem consumeList_commutes {s : Text} {tokens : List Token} (h : Commutes s tokens)
    (rest : Bytes) : consumeList consume tokens (s.toBytes ++ rest) = some rest := by
  unfold consume
  rw [consumeList_literals Token.encode, consumeLiteral_eq_some, h.bytes]

/-- An out-of-range byte anywhere in the input prevents successful tokenization. -/
theorem tokenizeBytes_none {bs : Bytes} (h : ∃ b ∈ bs, 128 ≤ b.toNat) :
    tokenizeBytes? bs = none :=
  Silmaril.Proofs.Formats.Tokenization.Ascii.tokenizeBytes_none h

end Silmaril.Formats.Tokenization.Ascii
end
