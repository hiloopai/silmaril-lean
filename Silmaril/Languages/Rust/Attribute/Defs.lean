module

public import Silmaril.Languages.Rust.Token.Defs

/-! # Source attributes in the Rust 2024 fragment -/

@[expose] public section

namespace Silmaril.Languages.Rust

/-- Outer attributes have just `#`. Inner attributes also have a written `!`. -/
inductive AttributeStyle where
  | outer
  | inner (bangSpan : Span)
  deriving Repr

/-- One simple-path segment as spelled, including a raw identifier marker or a
path keyword when written. -/
structure AttributePathSegment where
  span : Span
  spelling : String
  deriving Repr

/-- An unresolved attribute path, including an optional initial `::` and
the spans of the `::` separators before subsequent segments. -/
structure AttributePath where
  span : Span
  leadingColonColon : Option Span
  head : AttributePathSegment
  tail : List (Span × AttributePathSegment)
  deriving Repr

/-- Optional input after the path. Payloads retain grouped tokens, including
their original spans and punctuation spacing. The grouped layer omits ordinary
trivia. An `equals` input is an opaque, nonempty sequence in parsed output. -/
inductive AttributeInput where
  | bare
  | delimited (delimiter : Delimiter) (openSpan closeSpan : Span) (trees : List TokenTree)
  | equals (eqSpan : Span) (trees : List TokenTree)
  deriving Repr

/-- The optional Rust 2024 `unsafe(...)` wrapper around the path and input. -/
structure AttributeUnsafe where
  keywordSpan : Span
  openParenSpan : Span
  closeParenSpan : Span
  deriving Repr

/-- One attribute. Its half-open span runs from `#` through the closing `]`. -/
structure Attribute where
  span : Span
  hashSpan : Span
  style : AttributeStyle
  openBracketSpan : Span
  closeBracketSpan : Span
  unsafeWrapper : Option AttributeUnsafe
  path : AttributePath
  input : AttributeInput
  deriving Repr

end Silmaril.Languages.Rust
