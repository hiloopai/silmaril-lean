module

public import Silmaril.Formats.Tokenization.Ascii.Thms

@[expose] public section
namespace Silmaril.Formats.Tokenization.Ascii.Examples

example : tokenizeBytes? [] = some [] := by decide +kernel

-- NUL and DEL survive as atom payloads; HT and SP keep their whitespace token.
example : (tokenizeBytes? [0, 9, 32, 40, 65, 41, 127]).map (List.map Token.unicode) =
    some [.atom [_root_.Char.ofNat 0], .ws ['\t', ' '], .lparen, .atom ['A'],
      .rparen, .atom [_root_.Char.ofNat 127]] := by decide +kernel

example : tokenizeBytes? [65, 128] = none := by decide +kernel
example : tokenizeBytes? [255] = none := by decide +kernel
example : tokenizeBytes? [0xC3, 0xA9] = none := by decide +kernel
example : Token.ofUnicode? (.atom ['Ā']) = none := by decide +kernel
example : ofUnicode? [.lparen, .ws [' '], .atom ['é']] = none := by decide +kernel

-- The full witness is checked for every ASCII text, with no `Simple` restriction.
example (s : Text) : ∃ tokens, tokenize? s = some tokens ∧
    tokens.map Token.unicode = SimpleLispToken.tokenize s.toChars ∧
    encodeList Token.encode tokens = s.toBytes ∧
    encodeList Token.encode tokens = Utf8.encode s.toChars := by
  obtain ⟨tokens, h⟩ := commutes s
  exact ⟨tokens, h.checked, h.unicode, h.bytes, h.utf8⟩

end Silmaril.Formats.Tokenization.Ascii.Examples
end
