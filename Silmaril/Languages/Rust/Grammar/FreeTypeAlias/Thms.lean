module

public import Silmaril.Languages.Rust.Grammar.FreeTypeAlias.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.FreeTypeAlias

public section

namespace Silmaril.Languages.Rust.Grammar

/-- Exact alias syntax, including both punctuation spans and untouched suffix. -/
theorem parseFreeTypeAliasTail_iff {eof : Nat} {keyword : Span} {trees rest : List TokenTree}
    {item : FreeTypeAlias} :
    parseFreeTypeAliasTail eof keyword trees = .ok (item, rest) ↔ FreeTypeAliasTail eof keyword trees item rest :=
  Proofs.parseFreeTypeAliasTail_iff

end Silmaril.Languages.Rust.Grammar
