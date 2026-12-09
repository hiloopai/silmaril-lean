module

public import Silmaril.Languages.Starlark.Frontend.Lexer.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Quoted

/-- The three closing characters are a prefix of the actual source, not the
normalized body. -/
@[expose] def TripleClose (quote : Char) (s : Cursor) : Prop :=
  ∃ tail, s.rest = quote :: quote :: quote :: tail

/-- Forward derivation for the normalized body and original end cursor, or
an unterminated diagnostic. The escaped unit cannot double as a closing
quote, and an unescaped close must win over all body steps. -/
inductive TripleScans (start : Position) (quote : Char) :
    Cursor → Except Diagnostic (List Char × Cursor) → Prop where
  | close {s} (close : TripleClose quote s) : TripleScans start quote s (.ok ([], s.popN 3))
  | eof {s} (empty : s.rest = []) :
      TripleScans start quote s (.error ⟨.unterminatedQuote, ⟨start, s.pos⟩⟩)
  | dangling {s tail} (slash : s.rest = '\\' :: tail) (notClose : ¬ TripleClose quote s)
      (empty : s.pop.rest = []) :
      TripleScans start quote s (.error ⟨.unterminatedQuote, ⟨start, s.pop.pos⟩⟩)
  | char {s c tail out} (head : s.rest = c :: tail) (notClose : ¬ TripleClose quote s)
      (notSlash : c ≠ '\\') (step : TripleScans start quote s.pop out) :
      TripleScans start quote s (out.map fun (body, next) => (Cursor.quotedChar c :: body, next))
  | escaped {s tail c rest out} (slash : s.rest = '\\' :: tail) (notClose : ¬ TripleClose quote s)
      (next : s.pop.rest = c :: rest) (step : TripleScans start quote s.pop.pop out) :
      TripleScans start quote s (out.map fun (body, endCursor) =>
        ('\\' :: Cursor.quotedChar c :: body, endCursor))

end Silmaril.Languages.Starlark.Frontend.Quoted
