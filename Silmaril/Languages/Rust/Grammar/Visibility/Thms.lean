module

public import Silmaril.Languages.Rust.Grammar.Visibility.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.Visibility

public section

namespace Silmaril.Languages.Rust.Grammar

/-- A successful prefix parse has an independent visibility derivation for the
same span-carrying AST and exactly the same suffix. An explicit restriction
derives its entire grouped path in `VisibilityPath`. -/
theorem parseVisibilityPrefix_sound {trees rest : List TokenTree} {visibility : Option Visibility}
    (h : parseVisibilityPrefix trees = .ok (visibility, rest)) :
    VisibilityPrefix trees visibility rest :=
  Proofs.Languages.Rust.Grammar.parseVisibilityPrefix_sound h

/-- Given a derivation in the supported visibility grammar, the executable
parser returns exactly its visibility and suffix, including the path AST of
an explicit restriction. -/
theorem parseVisibilityPrefix_complete {trees rest : List TokenTree} {visibility : Option Visibility}
    (h : VisibilityPrefix trees visibility rest) :
    parseVisibilityPrefix trees = .ok (visibility, rest) :=
  Proofs.Languages.Rust.Grammar.parseVisibilityPrefix_complete h

end Silmaril.Languages.Rust.Grammar
