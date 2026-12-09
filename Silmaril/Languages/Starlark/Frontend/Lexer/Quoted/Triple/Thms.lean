module

public import Silmaril.Languages.Starlark.Frontend.Lexer.Quoted.Triple.Defs
import Silmaril.Proofs.Languages.Starlark.Frontend.TripleQuoted

public section

namespace Silmaril.Languages.Starlark.Frontend.Quoted

/-- With the source-derived budget, scanning recognizes exactly the
relationally selected closing delimiter or reached untermination. -/
theorem tripleScans_iff (start : Position) (quote : Char) (fuel : Nat) (s : Cursor)
    (enough : s.rest.length < fuel) (out : Except Diagnostic (List Char × Cursor)) :
    TripleScans start quote s out ↔ tripleQuoteBody start quote fuel s [] = out :=
  Proofs.Languages.Starlark.Frontend.TripleQuoted.scan_iff start quote fuel s enough out

end Silmaril.Languages.Starlark.Frontend.Quoted
