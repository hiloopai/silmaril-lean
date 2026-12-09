module

public import Silmaril.Formats.SExp.WatRender.Bytes.Defs
import Silmaril.Proofs.Formats.SExp.WatRender.Bytes

/-! # Read-back of printed WAT documents by the byte-escape lexer

* **Document read-back** (`sexpWatByteExec?_printDoc`): if every tree is `PrintableBytes f`,
  then `sexpWatByteExec? .core3` reads the printed document back as exactly `doc trees`.
  `sexpWatByteExec?` tries the original lexer first. When that attempt succeeds, its result
  and the byte lexer's reading both denote the text under `sexpWat`, which is functional, so
  they are equal. When it fails, the byte lexer's reading is returned. Either way the result
  is `doc trees`; the theorem assumes nothing about which branch runs.
* **Token lemmas** for concrete atom printers:
  * `lexGoBytes_run`: a `Tidchar` run;
  * `lexGoBytes_str`: a string literal whose body `byteStrBody?` decodes to `bytes`;
  * `byteStrBody?_escape`, `byteStrBody?_plain`, `byteStrBody?_quote`: the decoder's steps. An
    escape `\h₁h₂` is exactly the byte `16 * hexVal h₁ + hexVal h₂`, a plain character is its
    UTF-8 bytes, and `"` ends the body. Escaped bytes need not form valid UTF-8.
-/

@[expose] public section

namespace Silmaril.Formats.SExpEncoding.Wat.Render

open Silmaril Silmaril.Formats.SExpPrinter

/-- A `Tidchar` run followed by a safe character is one classified atom of the byte lexer. -/
theorem lexGoBytes_run {c : Char} {cs rest : Chars} (n : Nat) (hc : IsIdChar c)
    (h : ∀ d ∈ cs, IsIdChar d) (hr : SafeNext rest) :
    lexGoBytes .core3 (n + 1) (c :: cs ++ rest) =
      (Tok.atom (classify (c :: cs)) :: ·) <$> lexGoBytes .core3 n rest :=
  Proofs.Formats.SExp.WatRender.Bytes.lexGoBytes_run n hc h hr

/-- A string literal whose body decodes to `bytes`, followed by a safe character, is the single
string atom `bytes`. -/
theorem lexGoBytes_str {cs b rest : Chars} {bytes : List UInt8} (n : Nat)
    (hb : byteStrBody? cs = some (b, bytes, rest)) (hl : bytes.length < 2 ^ 32)
    (hr : SafeNext rest) :
    lexGoBytes .core3 (n + 1) ('"' :: cs) =
      (Tok.atom (.str bytes) :: ·) <$> lexGoBytes .core3 n rest :=
  Proofs.Formats.SExp.WatRender.Bytes.lexGoBytes_str n hb hl hr

/-- An escape `\h₁h₂` decodes to exactly the byte `16 * hexVal h₁ + hexVal h₂`. -/
theorem byteStrBody?_escape {h₁ h₂ : Char} (r : Chars) (hh : IsHexDigit h₁ ∧ IsHexDigit h₂) :
    byteStrBody? ('\\' :: h₁ :: h₂ :: r) = (byteStrBody? r).map fun br =>
      ('\\' :: h₁ :: h₂ :: br.1, UInt8.ofNat (16 * hexVal h₁ + hexVal h₂) :: br.2.1, br.2.2) :=
  Proofs.Formats.SExp.WatRender.Bytes.byteStrBody?_escape r hh

/-- A plain character decodes to its UTF-8 bytes. -/
theorem byteStrBody?_plain {c : Char} (r : Chars) (hc : PlainStrChar c) :
    byteStrBody? (c :: r) = (byteStrBody? r).map fun br =>
      (c :: br.1, String.utf8EncodeChar c ++ br.2.1, br.2.2) :=
  Proofs.Formats.SExp.WatRender.Bytes.byteStrBody?_plain r hc

/-- The closing quote ends the string body. -/
theorem byteStrBody?_quote (r : Chars) : byteStrBody? ('"' :: r) = some ([], [], r) :=
  Proofs.Formats.SExp.WatRender.Bytes.byteStrBody?_quote r

/-- **Read-back of printed documents by the byte-escape lexical check.** -/
theorem sexpWatByteExec?_printDoc (f : Atom → String) (trees : List SExp)
    (h : ∀ x ∈ trees, PrintableBytes f x) :
    sexpWatByteExec? .core3 (String.intercalate "\n" (trees.map (printSExp2With f))) =
      some (listOf trees) :=
  Proofs.Formats.SExp.WatRender.Bytes.sexpWatByteExec_doc f trees h

end Silmaril.Formats.SExpEncoding.Wat.Render
