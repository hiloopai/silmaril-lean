module

public import Silmaril.Formats.SExp.SimpleToken.Thms

/-! # The simple Lisp tokenizer: examples

The tokenizer is well-founded, so examples evaluate it with its `@[simp]` step
equations rather than by `decide`; the dotted reader `DottedSExp.parse?` is
fuel-driven and evaluates in the kernel, so parse-level facts use `decide`. -/

namespace Silmaril.Formats.SimpleLispToken

open Silmaril.Formats

/-! ## Preserving: whitespace runs are kept as tokens -/

example : tokenize "(a b)".toList =
    [.lparen, .atom ['a'], .ws [' '], .atom ['b'], .rparen] := by
  simp [SExpLexical.takeToken, DottedSExp.isSpace, DottedSExp.isDelimiter, isAtomChar]

/-- A whitespace run of several characters is a single `ws` token; a multi-character atom is a
single `atom` token. -/
example : tokenize "foo   bar".toList =
    [.atom ['f', 'o', 'o'], .ws [' ', ' ', ' '], .atom ['b', 'a', 'r']] := by
  simp [SExpLexical.takeToken, DottedSExp.isSpace, DottedSExp.isDelimiter, isAtomChar]

/-- Leading whitespace is its own token at the front. -/
example : tokenize "  a".toList = [.ws [' ', ' '], .atom ['a']] := by
  simp [SExpLexical.takeToken, DottedSExp.isSpace]

/-! ## Filtered: `significant` drops the whitespace tokens -/

example : significant "(a b)".toList = [.lparen, .atom ['a'], .atom ['b'], .rparen] := by
  simp [significant, filterWhitespace, Tok.isWhitespace, SExpLexical.takeToken,
    DottedSExp.isSpace, DottedSExp.isDelimiter, isAtomChar]

example : significant "  (a   b)  ".toList = [.lparen, .atom ['a'], .atom ['b'], .rparen] := by
  simp [significant, filterWhitespace, Tok.isWhitespace, SExpLexical.takeToken,
    DottedSExp.isSpace, DottedSExp.isDelimiter, isAtomChar]

/-! ## Round trip (lossless preserving tokenizer) -/

example : detokenize (tokenize "(a (b c) d)".toList) = "(a (b c) d)".toList :=
  detokenize_tokenize _

/-! ## Whitespace insensitivity of the dotted parse (`parse?_congr`, shown concretely) -/

/-- Interior whitespace runs do not matter. -/
example : DottedSExp.parse? "(a b)" = DottedSExp.parse? "(a   b)" := by decide
/-- Leading and trailing whitespace do not matter. -/
example : DottedSExp.parse? "  (a b)  " = DottedSExp.parse? "(a b)" := by decide
/-- All three together. -/
example : DottedSExp.parse? "(a(b)c)" = DottedSExp.parse? "  ( a ( b ) c )  " := by decide

/-! ## Honesty: outside the `Simple` fragment the tokenizer and reader diverge

The tokenizer treats `.` as an ordinary atom character, so it is total and lossless on `"."`.
The dotted reader instead reads a lone `.` as the consing dot, which is not a datum, so the
bridge theorems are stated only for `Simple` input. -/

example : tokenize ".".toList = [.atom ['.']] := by
  simp [SExpLexical.takeToken, DottedSExp.isSpace]
example : DottedSExp.parse? "." = none := by decide

end Silmaril.Formats.SimpleLispToken
