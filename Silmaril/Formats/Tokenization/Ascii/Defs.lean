module

public import Silmaril.Formats.Ascii.Checked.Thms
public import Silmaril.Formats.Tokenization.Thms
public import Silmaril.Formats.SExp.SimpleToken.Thms

/-!
# Checked ASCII adapter for the Unicode simple Lisp tokenizer

This preserves the existing tokenizer's parentheses, whitespace, and atom
boundaries. Its Unicode tokenizer is total and lossless on arbitrary characters;
reader agreement still has the existing `Simple` precondition. The adapter
checks every payload, including controls and DEL, and rejects non-ASCII.
It reuses the Unicode scanner; it is not an independent byte scanner.
-/

@[expose] public section
namespace Silmaril.Formats.Tokenization.Ascii

abbrev Text := Formats.Ascii.Checked.Text

/-- A token all of whose spelling characters are standard ASCII. -/
structure Token where
  unicode : SimpleLispToken.Tok
  ascii : ∀ c ∈ unicode.chars, c.toNat < 128
  deriving DecidableEq

namespace Token

/-- Reject a Unicode token containing any non-ASCII character. -/
def ofUnicode? (t : SimpleLispToken.Tok) : Option Token :=
  if h : ∀ c ∈ t.chars, c.toNat < 128 then some ⟨t, h⟩ else none

/-- Exact one-byte spelling of a checked ASCII token. -/
def encode (t : Token) : Bytes := t.unicode.chars.map Silmaril.Ascii.toByte

end Token

/-- Check a whole Unicode token stream, preserving order and boundaries. -/
def ofUnicode? : List SimpleLispToken.Tok → Option (List Token)
  | [] => some []
  | t :: ts => do
      let a ← Token.ofUnicode? t
      let rest ← ofUnicode? ts
      pure (a :: rest)

/-- ASCII tokenizer interface: adapt the existing Unicode tokenizer's output. -/
def tokenize? (s : Text) : Option (List Token) :=
  ofUnicode? (SimpleLispToken.tokenize s.toChars)

/-- Checked entry from raw bytes; bytes above `7F` fail before tokenization. -/
def tokenizeBytes? (bs : Bytes) : Option (List Token) :=
  (Formats.Ascii.Checked.Text.ofBytes? bs).bind tokenize?

/-- Literal token denotation in the existing byte tokenization framework. -/
abbrev family : Family Token := graph Token.encode

/-- Literal consumer for the checked token spellings. -/
def consume (t : Token) : Bytes → Option Bytes := consumeLiteral t.encode

/-- The full ASCII/Unicode/UTF-8 triangle for one token stream and input.
The equalities retain whitespace and every exact byte. -/
structure Commutes (s : Text) (tokens : List Token) : Prop where
  checked : tokenize? s = some tokens
  unicode : tokens.map Token.unicode = SimpleLispToken.tokenize s.toChars
  bytes : encodeList Token.encode tokens = s.toBytes
  utf8 : encodeList Token.encode tokens = Utf8.encode s.toChars

end Silmaril.Formats.Tokenization.Ascii
end
