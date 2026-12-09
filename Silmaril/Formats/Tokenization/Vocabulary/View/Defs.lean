module

public import Silmaril.Formats.Ascii.Checked.Defs
public import Silmaril.Formats.Tokenization.TokenListLike
public import Silmaril.Formats.Tokenization.Vocabulary.Defs

/-! # Checked vocabulary spelling views

Use `Compiled.row?` to distinguish a missing natural ID (`none`), a present
unspelled row (`some .unspelled`), and a present empty spelling
(`some (.spelled kind [])`). `Compiled.create?` checks presence and `Compiled.row`
reads the entire typed row. `Compiled.decode?` gives its arbitrary bytes in the
requested namespace, including `some []` for an empty spelling.

Each text view requires a complete spelling in the requested namespace. A
single-token UTF-8 view validates that token's bytes alone. The stream view
requires every token to have bytes in the requested namespace and validates
their concatenation. A UTF-8 scalar can cross token boundaries in that view.
The namespace identifies a row's spelling and carries no admission semantics.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization.Vocabulary.Compiled

open Formats.Ascii.Checked (Text)

universe u

/-- Decode the complete spelling of a typed ID as UTF-8. -/
def decodeUtf8? (v : Compiled) (kind : Kind) (token : v.Id) : Option String :=
  (v.decode? kind token).bind fun bytes => String.fromUTF8? bytes.toByteArray

/-- Decode the complete spelling of a typed ID as checked ASCII. -/
def decodeAscii? (v : Compiled) (kind : Kind) (token : v.Id) : Option Text :=
  (v.decode? kind token).bind Text.ofBytes?

variable {Seq : Type u} (v : Compiled) [TokenListLike Seq v.Id]

/-- Concatenate spellings in projection order. Any missing spelling causes failure. -/
def decodeStreamBytes? (kind : Kind) (tokens : Seq) : Option Bytes :=
  ((TokenListLike.toTokenList tokens).mapM (v.decode? kind)).map (encodeList id)

/-- Decode UTF-8 after concatenating the complete byte spellings. -/
def decodeStreamUtf8? (kind : Kind) (tokens : Seq) : Option String :=
  (v.decodeStreamBytes? kind tokens).bind fun bytes => String.fromUTF8? bytes.toByteArray

/-- Check ASCII on the concatenated byte spellings. -/
def decodeStreamAscii? (kind : Kind) (tokens : Seq) : Option Text :=
  (v.decodeStreamBytes? kind tokens).bind Text.ofBytes?

end Silmaril.Formats.Tokenization.Vocabulary.Compiled
