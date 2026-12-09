module

public import Silmaril.Formats.SExp.WatRender.Defs
public import Silmaril.Formats.SExp.EncodingWatByteLexer

@[expose] public section

/-! # Printed WAT documents and the byte-escape lexer: the lexical contract

`WatRender/Defs.lean` states when a printed document is read back by the original executable
lexer `lexGo`. This file states the same contract for the additive byte-escape lexer
`lexGoBytes` (`EncodingWatByteLexer.lean`), which also reads two-hex-digit escapes `\hh` inside
string literals and decodes each one to exactly that byte:

* `AtomOKBytes f a`: the atom printer `f` writes `a` as non-empty text that `lexGoBytes` reads
  as the single token `a` whenever a space, a newline, `)` or the end of input follows
  (`SafeNext`).
* `PrintableBytes f x`: `x` is a proper tree of such atoms, and the first element of every list
  does not print starting with `;` or `@`.

The read-back theorem is `sexpWatByteExec?_printDoc` (`WatRender/Bytes/Thms.lean`). It is about
`sexpWatByteExec?`, which tries the original lexer first; the theorem covers both outcomes of
that first attempt.
-/

namespace Silmaril.Formats.SExpEncoding.Wat.Render

open Silmaril Silmaril.Formats.SExpPrinter

variable (f : Atom → String)

/-- The atom printer `f` writes `a` as one token of the byte-escape lexer. -/
def AtomOKBytes (a : Atom) : Prop :=
  (f a).toList ≠ [] ∧ ∀ n rest, SafeNext rest →
    lexGoBytes .core3 (n + 1) ((f a).toList ++ rest) =
      (Tok.atom a :: ·) <$> lexGoBytes .core3 n rest

/-- Trees printable for the byte-escape lexer: proper lists of `AtomOKBytes` atoms, where no
list's first element prints starting with `;` or `@`. -/
inductive PrintableBytes : SExp → Prop where
  | atom {a : Atom} : AtomOKBytes f a → PrintableBytes (.atom a)
  | list {xs : List SExp} : (∀ x ∈ xs, PrintableBytes x) →
      (∀ x, xs.head? = some x → (pr f x).head? ≠ some ';' ∧ (pr f x).head? ≠ some '@') →
      PrintableBytes (listOf xs)

end Silmaril.Formats.SExpEncoding.Wat.Render
