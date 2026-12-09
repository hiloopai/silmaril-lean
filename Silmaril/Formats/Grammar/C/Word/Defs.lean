module

public import Silmaril.Formats.Grammar.Alphabet.Prefix.Defs
public import Silmaril.Formats.Grammar.C.Literal.Defs

/-!
# C99, C11 and C17 ASCII words

This prefix parser expects input at a word-token boundary. Its ASCII subset of
§6.4.2.1 allows letters and underscore at the start and also allows decimal
digits after the start. It classifies the whole word by the phase 7 keyword
inventory in §6.4.1. See the pinned WG14 drafts in
`Silmaril.Formats.Grammar.C.Defs`. Classification concerns token kinds.
Reserved identifier names require the separate rules in §7.1.3.

The profile treats a high byte or backslash as a boundary. Unicode and
universal character names may extend an ISO C identifier across such a boundary.
Source mapping, line splicing, preprocessing (including preprocessing numbers,
header names and macros), comments and literals are outside this profile.
Keyword classification assumes preprocessing has resolved token boundaries.
-/

@[expose] public section

namespace Silmaril.Formats.Grammar.C.Word

open Alphabet (cIdentifierStart cIdentifierContinue)
open Tokenization.Literal (utf8 utf8Lookup)

inductive Kind where
  | keyword
  | identifier
  deriving DecidableEq, Repr

structure Token where
  spelling : Tokenization.Bytes
  kind : Kind
  deriving DecidableEq, Repr

/-- A complete ASCII word spelling, with a separate start class. -/
def IsSpelling : Tokenization.Bytes → Prop
  | [] => False
  | first :: tail =>
    [first] ∈ (cIdentifierStart none).byteRegex.eval Empty.elim ∧
      tail ∈ (cIdentifierContinue none true).byteRegex.star.eval Empty.elim

/-- Exact byte spellings of the named edition's keyword inventory. -/
def IsKeyword (edition : Edition) (spelling : Tokenization.Bytes) : Prop :=
  ∃ word ∈ keywords edition, utf8 word = spelling

/-- Recognize one maximal word spelling at the front of the supplied bytes. -/
def parseSpelling : Prefix.Parser Tokenization.Bytes :=
  Prefix.bind (cIdentifierStart none).byteParser fun first input =>
    ((cIdentifierContinue none true).manyBytes input).map fun (tail, rest) =>
      (first :: tail, rest)

/-- Look up the complete spelling in the existing keyword trie via its byte interface. -/
def classify (edition : Edition) (spelling : Tokenization.Bytes) : Kind :=
  if (utf8Lookup (keywordDictionary edition).lookup spelling).isSome then .keyword else .identifier

/-- Scan the word first, then classify it. -/
def parse (edition : Edition) : Prefix.Parser Token := fun input =>
  (parseSpelling input).map fun (spelling, rest) => (⟨spelling, classify edition spelling⟩, rest)

/-- Report the unchanged spelling and suffix and the relative byte offset of the suffix. -/
def observe (edition : Edition) (input : Tokenization.Bytes) : Option (Prefix.Observation Token) :=
  Prefix.observe (parse edition) input

/-- Exact decomposition, maximality at the boundary and whole-spelling precedence. -/
def Matches (edition : Edition) : Prefix.Spec Token := fun input token rest =>
  input = token.spelling ++ rest ∧ IsSpelling token.spelling ∧
    (cIdentifierContinue none true).Stops rest ∧
    (token.kind = .keyword ↔ IsKeyword edition token.spelling)

end Silmaril.Formats.Grammar.C.Word

end
