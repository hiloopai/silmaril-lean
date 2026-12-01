module

public import Silmaril.Formats.SExp.Dotted.Thms

/-!
# A small whitespace-aware tokenizer for a simple Lisp dialect

This is a deliberately tiny tokenizer, scoped to the **simple** fragment of the
Lisp-family text syntax: parentheses, whitespace runs, and bare atoms. It has no
strings, quoted `|…|` symbols, line comments, or the consing dot `.`; those are
exactly the features whose opening characters (`"`, `;`, `|`, `.`) are excluded
by `Simple`.

Unlike the reader lexers in `Silmaril.Formats.SExp.Reader`, which *skip*
atmosphere, this tokenizer keeps whitespace explicit, as `Tok.ws` run tokens. A
policy knob (`filterWhitespace`) chooses between the **preserving** view
(`tokenize`, which is lossless: `detokenize (tokenize s) = s`) and the
**filtered** view (`significant`, which drops whitespace). The filtered view is
the one that feeds parsing: leading, trailing and interior whitespace runs all
land in `Tok.ws` tokens, which the filter removes, so they do not change the
significant token stream.

`Thms` relates the filtered token stream to the existing dotted-S-expression
reader `Silmaril.Formats.DottedSExp`: on `Simple` input, `significant (tokenize s)`
— mapped to reader tokens by `reader` — is exactly a declarative tokenization
(`DottedSExp.Tokenizes`) of `s`. Chained through `DottedSExp.parse?_iff_tokenizes`
this makes the parse a function of the significant tokens alone, which is the
honest statement of whitespace insensitivity for this fragment.

`Simple` is a deliberately conservative *sufficient* domain for the bridge, not
the maximal set on which the tokenizer and reader agree. It is dot-free as a
whole, which is stronger than needed: the reader only treats a *lone* `.` as the
consing dot, so an embedded dot (`a.b`) is an ordinary bare symbol that both the
reader and this tokenizer would handle identically, yet `Simple` still excludes
it. The point of `Simple` is a clean, checkable fragment where agreement is
guaranteed; characterizing the exact (maximal) agreement set is left open.
Outside `Simple`, `tokenize` is still total and lossless, but agreement with the
reader's lexing is no longer guaranteed (for example a lone `.` becomes an atom
here but the consing dot there, and `"`, `;`, `|` are ordinary atom characters
here rather than delimiters).

New definitions (no source).
-/

@[expose] public section

namespace Silmaril.Formats.SimpleLispToken

open Silmaril.Formats Silmaril.Formats.SExpReader Silmaril.Formats.SExpLexical
open Silmaril.Formats.DottedSExp (isSpace isDelimiter)

/-- Reader atoms (symbols or strings); this tokenizer only ever builds symbols. -/
abbrev Atom := SExpParser.Lexeme

/-- Tokens of the simple tokenizer. Whitespace and atom runs are nonempty on the
output of `tokenize`; `ws`/`atom` carry the exact characters consumed. -/
inductive Tok where
  | lparen
  | rparen
  | ws (run : List Char)
  | atom (chars : List Char)
  deriving DecidableEq, Repr

namespace Tok

/-- The characters a token stands for; `detokenize` is their concatenation. -/
def chars : Tok → List Char
  | .lparen => ['(']
  | .rparen => [')']
  | .ws run => run
  | .atom cs => cs

/-- A token carries no significance iff it is whitespace. -/
def isWhitespace : Tok → Bool
  | .ws _ => true
  | _ => false

end Tok

/-- Characters inside the simple dialect's scope: not a string quote, a comment
introducer, a quoted-symbol bar, or the consing dot. Within this scope every
character is a paren, whitespace, or an atom character. -/
def Simple (c : Char) : Bool := c != '"' && c != ';' && c != '|' && c != '.'

/-- A maximal atom character: not a delimiter and not the dot. -/
def isAtomChar (c : Char) : Bool := !isDelimiter c && c != '.'

/-- The rest of the input never grows under `takeToken`. -/
theorem takeToken_snd_length_le (p : Char → Bool) :
    ∀ xs : List Char, (takeToken p xs).2.length ≤ xs.length
  | [] => Nat.le_refl 0
  | c :: xs => by
      unfold takeToken
      split
      · cases h : takeToken p xs with
        | mk w rest =>
            have ih : rest.length ≤ xs.length := by
              have := takeToken_snd_length_le p xs; rw [h] at this; exact this
            exact Nat.le_succ_of_le ih
      · simp

/-- Split the input into its leading tokens: a whitespace run, a paren, or a
maximal atom run, repeatedly. Whitespace and atom runs are maximal and nonempty;
consecutive non-whitespace tokens carry no whitespace between them. -/
def tokenize : List Char → List Tok
  | [] => []
  | c :: cs =>
      if isSpace c then
        Tok.ws (c :: (takeToken isSpace cs).1) :: tokenize (takeToken isSpace cs).2
      else if c = '(' then
        Tok.lparen :: tokenize cs
      else if c = ')' then
        Tok.rparen :: tokenize cs
      else
        Tok.atom (c :: (takeToken isAtomChar cs).1) :: tokenize (takeToken isAtomChar cs).2
  termination_by xs => xs.length
  decreasing_by
    · simp_wf
      exact Nat.lt_succ_of_le (takeToken_snd_length_le isSpace cs)
    · simp_wf
    · simp_wf
    · simp_wf
      exact Nat.lt_succ_of_le (takeToken_snd_length_le isAtomChar cs)

/-- Reassemble the characters a token list stands for. -/
def detokenize (ts : List Tok) : List Char := (ts.map Tok.chars).flatten

/-- The whitespace-filtering policy: drop every whitespace token. -/
def filterWhitespace (ts : List Tok) : List Tok := ts.filter (fun t => !t.isWhitespace)

/-- The significant token stream of the input: filtered whitespace. -/
def significant (s : List Char) : List Tok := filterWhitespace (tokenize s)

/-- Map a significant token to the reader token it stands for (`none` for
whitespace, which never survives `significant`). -/
def toReader : Tok → Option (Token Atom Unit)
  | .lparen => some (.open none () true)
  | .rparen => some (.close ())
  | .atom cs => some (.atom (.symbol (String.ofList cs)))
  | .ws _ => none

/-- The reader token string a token list stands for (dropping whitespace). -/
def reader (ts : List Tok) : List (Token Atom Unit) := ts.filterMap toReader

end Silmaril.Formats.SimpleLispToken
