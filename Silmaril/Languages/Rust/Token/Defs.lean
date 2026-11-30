module

public import Silmaril.Languages.Rust.Source.Defs

/-!
# Rust source tokens

The raw layer preserves spellings, trivia and individual delimiters. The tree
layer records balanced physical groups and single-character punctuation with
spacing, following the source-facing part of the Rust 1.85.0
[`proc_macro` interface](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/library/proc_macro/src/lib.rs).
The two layers have their own carriers. This module provides types and
contracts for a scanner and grouping pass.
-/

@[expose] public section

namespace Silmaril.Languages.Rust

/-- A pair of physical source delimiters. Angle brackets are punctuation. -/
inductive Delimiter where
  | paren
  | brace
  | bracket
  deriving DecidableEq, Repr

/-- Whether a punctuation leaf can join the following leaf. -/
inductive Spacing where
  | alone
  | joint
  deriving DecidableEq, Repr

/-- Shape of an individual raw lexeme. Words include keywords and keep their
raw-identifier marker. Lifetimes still include the apostrophe in their spelling. -/
inductive RawKind where
  | word (raw : Bool)
  | lifetime
  | decimal
  | punct (c : Char)
  | openDelim (delim : Delimiter)
  | closeDelim (delim : Delimiter)
  | whitespace
  | lineComment
  | blockComment
  | docComment
  deriving DecidableEq, Repr

/-- A raw lexeme with its exact spelling and byte span. -/
structure Lexeme where
  span : Span
  kind : RawKind
  text : String
  deriving DecidableEq, Repr

/-- Successful scanner output. The lexemes partition the bytes from zero to
`eofByte` in order. Concatenating their `text` recovers the original string,
including trivia. -/
structure RawStream where
  private mk ::
  profile : Profile
  eofByte : Nat
  lexemes : List Lexeme

/-- A significant leaf. Words retain original spelling, including any `r#`.
Ordinary punctuation is joint if the next raw lexeme at the same level is
punctuation with an adjacent byte range. Trivia and physical delimiters break
this adjacency. The lifetime projection emits a joint apostrophe followed by
a word, with separate byte spans. Spacing of preceding punctuation is decided
before that projection. Thus the ampersand in `&'a` is alone. -/
inductive Leaf where
  | word (spelling : String)
  | decimal (digits : String)
  | punct (c : Char) (spacing : Spacing)
  deriving DecidableEq, Repr

/-- A source leaf or balanced physical group with both delimiter spans.
Children are in source order. -/
inductive TokenTree where
  | leaf (span : Span) (token : Leaf)
  | group (delim : Delimiter) (openSpan closeSpan : Span) (children : List TokenTree)
  deriving Repr

/-- The leaf range or the range from the opening to the closing delimiter. -/
def TokenTree.span : TokenTree → Span
  | .leaf span _ => span
  | .group _ openSpan closeSpan _ => ⟨openSpan.startByte, closeSpan.endByte⟩

/-- Successful grouping output after dropping ordinary trivia. Grouping
diagnoses mismatched or unclosed delimiters and reports doc comments as
unsupported in this source profile. The source length is kept for diagnostics
at EOF even when the source ends with trivia. -/
structure TokenStream where
  private mk ::
  profile : Profile
  eofByte : Nat
  trees : List TokenTree

end Silmaril.Languages.Rust
