module

public import Silmaril.Languages.Starlark.FloatText.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.FloatText

public section

namespace Silmaril.Languages.Starlark.FloatText

/-- Whole-string recognition yields the same exact signed coefficient and
scale as the positional-weight grammar. -/
theorem readsToken_iff (chars : List Char) (token : Token) :
    ReadsToken chars token ↔ parse chars = some token :=
  Proofs.Languages.Starlark.FloatText.readsToken_iff chars token

end Silmaril.Languages.Starlark.FloatText
