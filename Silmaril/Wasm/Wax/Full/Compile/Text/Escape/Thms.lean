module

public import Silmaril.Wasm.Wax.Full.Compile.Text.Escape.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Text.Escape
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Text.Lexical

public section

/-! # WAT strings and identifiers: read-back theorems

The renderer's string and identifier spellings are read back exactly by the checkers
of `Defs`, and the reader stops at the end of the token. The proofs are in
`Silmaril/Proofs/Wasm/Wax/Full/Compile/Text/Escape.lean`. -/

namespace Silmaril.Wasm.Wax.Full.Escape

/-- A rendered string body, followed by its closing quote, reads back as the original
bytes, and the reader resumes right after the quote. This holds in both of upstream's
modes: readable text and all-`\hh` binary data. -/
theorem readStringBody_escapeChars (b : ByteArray) (rest : List Char) :
    readStringBody (escapeChars b ++ '"' :: rest) = some (b.data.toList, rest) :=
  Silmaril.Proofs.Wasm.Wax.Full.Compile.Text.Escape.readStringBody_escapeChars b rest

/-- A rendered `$id` reads back as the identifier when the next character cannot
continue a plain identifier (end of input, a space, a parenthesis, …). -/
theorem readId_idSpelling (x : String) (rest : List Char)
    (hr : ∀ c ∈ rest.head?, isIdChar c = false) :
    readId ((idSpelling x).toList ++ rest) = some (x, rest) :=
  Silmaril.Proofs.Wasm.Wax.Full.Compile.Text.Escape.readId_idSpelling x rest hr

/-! ## Against the formal WAT lexical grammar

The renderer's string literals and identifiers are tokens of the repository's formal
lexical grammar (`Formats.SExpEncoding.Wat`, the Core 3.0 profile), and denote exactly
what was rendered. Unlike the read-back theorems above, these use the independent
grammar: `StringLit` (`Tstring`) and `RunAtom3` (`Tid`, including the quoted `$"…"` form). -/

open Silmaril.Formats.SExpEncoding.Wat in
/-- A rendered string literal is a `Tstring` denoting exactly its bytes, in both
spellings (readable UTF-8 and all-`\hh`). -/
theorem stringLit_quoteBytes (b : ByteArray) (h : b.size < 2 ^ 32) :
    StringLit (quoteBytes b).toList b.data.toList :=
  Silmaril.Proofs.Wasm.Wax.Full.Compile.Text.Lexical.stringLit_quoteBytes b h

open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat in
/-- A rendered identifier is a Core 3.0 `Tid` token denoting exactly the identifier. The
empty identifier, which upstream spells `$""`, is outside the grammar. -/
theorem runAtom3_idSpelling (x : String) (hne : x ≠ "") (h : x.toUTF8.size < 2 ^ 32) :
    RunAtom3 (idSpelling x).toList (.id x) :=
  Silmaril.Proofs.Wasm.Wax.Full.Compile.Text.Lexical.runAtom3_idSpelling x hne h

end Silmaril.Wasm.Wax.Full.Escape
