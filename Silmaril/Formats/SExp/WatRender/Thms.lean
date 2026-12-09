module

public import Silmaril.Formats.SExp.WatRender.Defs
import Silmaril.Proofs.Formats.SExp.WatRender

/-! # Read-back of printed WAT documents

`sexpWatExec?_printDoc`: if every tree is `Printable f`, the executable lexer and bracketer read
the printed document back as exactly `doc trees`. With `sexpWat_of_exec` the text then denotes
the document under the Core 3.0 lexical grammar `sexpWat3`. The proof needs no check at run
time.

The token lemmas `lexGo_run` (a `Tidchar` run) and `lexGo_str` (a string literal without
escapes) discharge `AtomOK` for concrete atom printers.
-/

@[expose] public section

namespace Silmaril.Formats.SExpEncoding.Wat.Render

open Silmaril Silmaril.Formats.SExpPrinter

/-- A `Tidchar` run followed by a safe character lexes as one classified atom. -/
theorem lexGo_run {c : Char} {cs rest : Chars} (n : Nat) (hc : IsIdChar c)
    (h : ∀ d ∈ cs, IsIdChar d) (hr : SafeNext rest) :
    lexGo .core3 (n + 1) (c :: cs ++ rest) =
      (Tok.atom (classify (c :: cs)) :: ·) <$> lexGo .core3 n rest :=
  Proofs.Formats.SExp.WatRender.lexGo_run n hc h hr

/-- A string literal without escapes, followed by a safe character, lexes as one string atom. -/
theorem lexGo_str {cs rest : Chars} (n : Nat) (h : ∀ d ∈ cs, PlainStrChar d)
    (hl : (cs.flatMap String.utf8EncodeChar).length < 2 ^ 32) (hr : SafeNext rest) :
    lexGo .core3 (n + 1) ('"' :: cs ++ '"' :: rest) =
      (Tok.atom (.str (cs.flatMap String.utf8EncodeChar)) :: ·) <$> lexGo .core3 n rest :=
  Proofs.Formats.SExp.WatRender.lexGo_str n h hl hr

/-- **Read-back of printed documents.** -/
theorem sexpWatExec?_printDoc (f : Atom → String) (trees : List SExp)
    (h : ∀ x ∈ trees, Printable f x) :
    sexpWatExec? .core3 (String.intercalate "\n" (trees.map (printSExp2With f))) =
      some (listOf trees) :=
  Proofs.Formats.SExp.WatRender.sexpWatExec_doc f trees h

end Silmaril.Formats.SExpEncoding.Wat.Render
