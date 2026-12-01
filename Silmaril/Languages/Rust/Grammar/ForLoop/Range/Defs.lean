module

public import Silmaril.Languages.Rust.Grammar.ForLoop.Defs
public import Silmaril.Languages.Rust.Grammar.Range.Defs

/-!
# Opt-in range iterators in for loops

The selected entry is separate from the ordinary expression grammar.
The iterator is a range of optional bare decimal bounds, with the
end required for an inclusive operator. The first outer brace group
bounds the header. Body children use the legacy block grammar.
-/

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- The source header of an explicitly selected range loop. -/
structure RangeForHeader where
  keywordSpan : Span
  pattern : Pattern
  inSpan : Span
  iterator : RangeExpr
  label : Option LoopLabel := none

def RangeForHeader.span (header : RangeForHeader) : Span :=
  ⟨forLoopStartByte header.label header.keywordSpan, header.iterator.span.endByte⟩

/-- The separate result of the range-for entry. The body keeps the
existing legacy block carrier. -/
structure RangeForLoop where
  header : RangeForHeader
  openBrace : Span
  closeBrace : Span
  body : Block

def RangeForLoop.span (loop : RangeForLoop) : Span :=
  ⟨forLoopStartByte loop.header.label loop.header.keywordSpan, loop.closeBrace.endByte⟩

/-- A decimal range occupies the entire iterator slice. Its exact
remainder begins at the body group. -/
inductive RangeForIteratorPrefix : List TokenTree → RangeExpr → List TokenTree → Prop where
  | beforeBrace {trees children suffix : List TokenTree} {iterator : RangeExpr}
      {openBrace closeBrace : Span} :
      RangeExprPrefix trees iterator [] →
      RangeForIteratorPrefix (trees ++ .group .brace openBrace closeBrace children :: suffix)
        iterator (.group .brace openBrace closeBrace children :: suffix)

/-- The selected header consumes the optional loop label, `for`, shared
pattern, `in`, and the range, leaving the entire body group in the suffix. -/
inductive RangeForHeaderPrefix : List TokenTree → RangeForHeader → List TokenTree → Prop where
  | header {keyword inSpan : Span} {trees patternInput iteratorInput rest : List TokenTree}
      {label : Option LoopLabel} {pattern : Pattern} {iterator : RangeExpr} :
      ForStart trees label keyword patternInput →
      ForPatternHead patternInput pattern inSpan iteratorInput →
      RangeForIteratorPrefix iteratorInput iterator rest →
      RangeForHeaderPrefix trees ⟨keyword, pattern, inSpan, iterator, label⟩ rest

/-- A selected header with its scoped legacy body and exact outer suffix. -/
inductive RangeForPrefix : List TokenTree → RangeForLoop → List TokenTree → Nat → Prop where
  | loop {trees children suffix : List TokenTree} {header : RangeForHeader}
      {openBrace closeBrace : Span} {entries : List LetBodyEntry} {ending : LetBodyEnding} :
      RangeForHeaderPrefix trees header (.group .brace openBrace closeBrace children :: suffix) →
      InitializedLetBodyWithTail closeBrace.startByte children entries ending →
      RangeForPrefix trees
        ⟨header, openBrace, closeBrace,
          .mk ⟨openBrace.startByte, closeBrace.endByte⟩
            (entries.map (·.statement) ++ ending.statements) ending.tailExpr⟩
        suffix (max (max (patternWeight header.pattern) 3)
          (initializedLetBodyWithTailFuel entries ending + 1))

end Silmaril.Languages.Rust.Grammar
