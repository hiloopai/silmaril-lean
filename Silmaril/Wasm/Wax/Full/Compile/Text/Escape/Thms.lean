module

public import Silmaril.Wasm.Wax.Full.Compile.Text.Escape.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Text.Escape

public section

/-! # WAT strings and identifiers: read-back theorems

The renderer's string and identifier spellings are read back exactly by the checkers
of `Defs`, and the reader stops at the end of the token. The proofs are in
`Silmaril/Proofs/Wasm/Wax/Full/Compile/Text/Escape.lean`. -/

namespace Silmaril.Wasm.Wax.Full.Text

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

end Silmaril.Wasm.Wax.Full.Text
