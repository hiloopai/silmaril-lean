module

public import Silmaril.Languages.Rust.Syntax.Defs

/-! # Nongeneric associated function syntax -/

@[expose] public section

namespace Silmaril.Languages.Rust

/-- The written header of an associated function. Parameters and types use
the existing function syntax. The optional return type includes its arrow. -/
structure AssociatedFnHeader where
  keywordSpan : Span
  name : Ident
  openParen : Span
  closeParen : Span
  params : List Param
  returnType : Option (Span × Ty)

/-- A trait signature ends with a semicolon. A definition retains both braces
and the block parsed with the ordinary function-body grammar. -/
inductive AssociatedFnBody where
  | declaration (semiSpan : Span)
  | definition (openBrace closeBrace : Span) (block : Block)

/-- From `fn` through the semicolon or closing brace, excluding decoration. -/
structure AssociatedFn where
  span : Span
  header : AssociatedFnHeader
  body : AssociatedFnBody

end Silmaril.Languages.Rust
