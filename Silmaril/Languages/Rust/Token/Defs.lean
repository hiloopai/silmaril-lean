module

public import Silmaril.Languages.Rust.Source.Defs

/-!
# Rust source tokens

The raw layer preserves spellings, trivia and individual delimiters. The tree
layer records balanced groups and single-character punctuation with spacing,
following the source-facing part of the Rust 1.85.0
[`proc_macro` interface](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/library/proc_macro/src/lib.rs).
The two layers have their own carriers. This module provides types and
contracts for a scanner and grouping pass.
-/

@[expose] public section

namespace Silmaril.Languages.Rust

/-- A kind of balanced delimiter pair. Angle brackets are punctuation. -/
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

/-- The radix of an integer token, independent of what its suffix means in an expression. -/
inductive IntegerBase where
  | decimal
  | binary
  | octal
  | hexadecimal
  deriving DecidableEq, Repr

/-- Literal kinds carried with their full spelling, including any suffix.
Unsuffixed integers use the dedicated decimal, binary, octal, and hexadecimal
cases. Numeric kinds also record the verbatim suffix when present. Float
tokens have a decimal point or exponent in their primary spelling. -/
inductive LiteralKind where
  | string
  | rawString
  | binary
  | octal
  | hexadecimal
  | suffixedInteger (base : IntegerBase) (suffix : String)
  | decimalFloat (suffix : Option String)
  | char
  | byteChar
  | byteString
  | rawByteString
  | cString
  | rawCString
  deriving DecidableEq, Repr

/-- Shape of an individual raw lexeme. Words include keywords and keep their
raw-identifier marker. Lifetimes still include the apostrophe in their spelling. -/
inductive RawKind where
  | word (raw : Bool)
  | lifetime
  | decimal
  | literal (kind : LiteralKind)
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
Literal leaves carry the complete token spelling, including quotes, escapes,
raw string hash markers, numeric base prefixes, separators, and suffixes.
Ordinary punctuation is joint if the next raw lexeme at the same level is
punctuation with an adjacent byte range. Trivia and physical delimiters break
this adjacency. The lifetime projection emits a joint apostrophe followed by
a word, with separate byte spans. Spacing of preceding punctuation is decided
before that projection. Thus the ampersand in `&'a` is alone. -/
inductive Leaf where
  | word (spelling : String)
  | decimal (digits : String)
  | literal (kind : LiteralKind) (spelling : String)
  | punct (c : Char) (spacing : Spacing)
  deriving DecidableEq, Repr

/-- A leaf or balanced group. Physical delimiters have their own byte spans.
For a bracket group generated from a doc comment, both delimiter spans and
all generated leaf spans are the full comment range. These repeated ranges
locate the origin of generated tokens, whose spellings may differ from the
corresponding source slice. Children are in token order. -/
inductive TokenTree where
  | leaf (span : Span) (token : Leaf)
  | group (delim : Delimiter) (openSpan closeSpan : Span) (children : List TokenTree)
  deriving Repr

/-- The leaf range or the range from the opening to the closing delimiter.
For generated doc tokens this is the full comment range. -/
def TokenTree.span : TokenTree → Span
  | .leaf span _ => span
  | .group _ openSpan closeSpan _ => ⟨openSpan.startByte, closeSpan.endByte⟩

/-- Successful grouping output after dropping ordinary trivia and projecting
doc comments to attributes. The source length is kept for diagnostics at EOF
even when the source ends with trivia. -/
structure TokenStream where
  private mk ::
  profile : Profile
  eofByte : Nat
  trees : List TokenTree

end Silmaril.Languages.Rust
