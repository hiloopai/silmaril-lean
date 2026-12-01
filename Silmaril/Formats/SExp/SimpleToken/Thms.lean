module

public import Silmaril.Formats.SExp.SimpleToken.Defs
import Silmaril.Proofs.Formats.SExp.SimpleToken.Basic

/-!
# The simple Lisp tokenizer: laws

* **lossless (preserving)**: the tokenizer keeps every character, so its output
  reassembles the input exactly (`detokenize_tokenize`);
* **filtered equals significant**: dropping whitespace tokens does not change the
  reader-token projection (`reader_significant`);
* **bridge to the dotted reader**: on `Simple` input, the reader-token projection
  of the tokenizer's output is a declarative tokenization of the input
  (`tokenizes_reader`), so the dotted-S-expression parse `DottedSExp.parse?`
  succeeds with `e` exactly when the shared phrase grammar derives `e` from the
  significant tokens (`parse?_iff_gram`);
* **whitespace insensitivity**: two `Simple` inputs with the same significant
  token stream parse to the same result (`parse?_congr`) — the honest statement
  of the preserving/filtered whitespace policy and of leading/trailing behavior.

The bridge domain is the `Simple` fragment (no strings `"…"`, line comments `;…`,
quoted symbols `|…|`, or the dot `.`). This is a *sufficient* fragment on which
the tokenizer and dotted reader agree, not the maximal one: it excludes embedded
dots (`a.b`) wholesale, even though the reader treats only a lone `.` specially.
See `Defs`.
-/

@[expose] public section

namespace Silmaril.Formats.SimpleLispToken

open Silmaril.Formats.SExpReader

/-! ## Step equations (useful for evaluating the tokenizer, which is well-founded). -/

@[simp] theorem tokenize_nil : tokenize [] = [] :=
  Silmaril.Proofs.Formats.SExp.SimpleToken.tokenize_nil

@[simp] theorem tokenize_ws {c : Char} {cs : List Char} (h : DottedSExp.isSpace c = true) :
    tokenize (c :: cs) =
      Tok.ws (c :: (SExpLexical.takeToken DottedSExp.isSpace cs).1) ::
        tokenize (SExpLexical.takeToken DottedSExp.isSpace cs).2 :=
  Silmaril.Proofs.Formats.SExp.SimpleToken.tokenize_ws h

@[simp] theorem tokenize_lparen {cs : List Char} :
    tokenize ('(' :: cs) = Tok.lparen :: tokenize cs :=
  Silmaril.Proofs.Formats.SExp.SimpleToken.tokenize_lparen

@[simp] theorem tokenize_rparen {cs : List Char} :
    tokenize (')' :: cs) = Tok.rparen :: tokenize cs :=
  Silmaril.Proofs.Formats.SExp.SimpleToken.tokenize_rparen

@[simp] theorem tokenize_atom {c : Char} {cs : List Char}
    (hsp : DottedSExp.isSpace c = false) (hlp : c ≠ '(') (hrp : c ≠ ')') :
    tokenize (c :: cs) =
      Tok.atom (c :: (SExpLexical.takeToken isAtomChar cs).1) ::
        tokenize (SExpLexical.takeToken isAtomChar cs).2 :=
  Silmaril.Proofs.Formats.SExp.SimpleToken.tokenize_atom hsp hlp hrp

/-- The preserving tokenizer is lossless: tokens reassemble the input. -/
theorem detokenize_tokenize (s : List Char) : detokenize (tokenize s) = s :=
  Silmaril.Proofs.Formats.SExp.SimpleToken.detokenize_tokenize s

/-- Filtering whitespace does not change the reader-token projection. -/
theorem reader_significant (s : List Char) : reader (significant s) = reader (tokenize s) :=
  Silmaril.Proofs.Formats.SExp.SimpleToken.reader_significant s

/-- On `Simple` input, the significant tokens are a declarative tokenization of the input in
the sense of the dotted reader. -/
theorem tokenizes_reader (s : List Char) (hdom : ∀ c ∈ s, Simple c = true) :
    DottedSExp.Tokenizes s (reader (tokenize s)) :=
  Silmaril.Proofs.Formats.SExp.SimpleToken.tokenizes_reader s hdom

/-- **The parse is a function of the significant tokens.** -/
theorem parse?_iff_gram (s : String) (hdom : ∀ c ∈ s.toList, Simple c = true)
    (e : DottedSExp.Datum) :
    DottedSExp.parse? s = some e ↔ Gram .datum (reader (tokenize s.toList)) e :=
  Silmaril.Proofs.Formats.SExp.SimpleToken.parse?_iff_gram s hdom e

/-- **Whitespace insensitivity.** -/
theorem parse?_congr (s t : String)
    (hs : ∀ c ∈ s.toList, Simple c = true) (ht : ∀ c ∈ t.toList, Simple c = true)
    (h : reader (tokenize s.toList) = reader (tokenize t.toList)) :
    DottedSExp.parse? s = DottedSExp.parse? t :=
  Silmaril.Proofs.Formats.SExp.SimpleToken.parse?_congr s t hs ht h

end Silmaril.Formats.SimpleLispToken
