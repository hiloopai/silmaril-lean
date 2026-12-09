module

public import Silmaril.Formats.SExp.EncodingWatFullLexer
public import Silmaril.Wasm.Wax.Full.Compile.Text.Escape.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamQuoteLexFull

/-! # The full WAT lexer reads Wax's quoted strings back to their exact bytes

Wax's printer spells a string through `Escape.quoteBytes`. Its body `Escape.escapeChars b` has
two modes:
* **readable**: the decoded characters, with `\t`, `\n`, `\r`, `\"` and `\\` escaped and every
  other character raw. This is used when `b` is valid UTF-8 and has no other control
  character and no DEL;
* **hex**: every byte as `\hh`, otherwise.

The production reader `CoreWat.textCore` lexes through `sexpWatFullExec?`. Its full lexer
`lexGoFull` reads string bodies with `fullStrBody?`, which accepts plain characters and the
mnemonic, `\hh` and `\u{…}` escapes.

* `fullStrBody_escapeChars`: in both modes, `fullStrBody?` reads `escapeChars b` followed by the
  closing quote back to exactly the bytes `b.data.toList` and the characters after the quote.
  The raw characters of the readable mode are exactly the reader's plain string characters.
  The hex digits are never read as a mnemonic or a `\u{…}` escape.
* `lexFull_quote`: so for every `b` with `b.size < 2 ^ 32`, `lexGoFull` reads
  `quoteBytes b ++ R` as the string atom `.str b.data.toList` followed by the tokens of `R`.
  This needs `R`'s own lexing and the profile's follow condition. The `2 ^ 32` bound is the
  lexer's own `u32` length guard on string atoms.

These are reusable, continuation-style lexer pieces: any proof lexing Wax-rendered text with a
quoted string can use them. They make no claim about a whole module.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Wasm.Wax.Full.Escape

/-- The full string reader reads Wax's escaped body back to exactly its bytes. -/
theorem fullStrBody_escapeChars (b : ByteArray) (rest : Chars) :
    (fullStrBody? (escapeChars b ++ '"' :: rest)).map (fun t => (t.2.1, t.2.2)) =
      some (b.data.toList, rest) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.QuoteLexFull.fullStrBody_escapeChars b rest

/-- **The quoted-string piece of the full lexer.** -/
theorem lexFull_quote (p : Profile) (b : ByteArray) (hb : b.size < 2 ^ 32) (R : Chars)
    (ts : List Tok) (N : Nat) (hR : ∀ m ≥ N, lexGoFull p m R = some ts)
    (hf : followAtomB p true R = true) :
    ∀ m ≥ N + (quoteBytes b).toList.length,
      lexGoFull p m ((quoteBytes b).toList ++ R) = some (.atom (.str b.data.toList) :: ts) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.QuoteLexFull.lexFull_quote p b hb R ts N hR hf

end Silmaril.Wasm.Wax.Full.Decompile.Param
