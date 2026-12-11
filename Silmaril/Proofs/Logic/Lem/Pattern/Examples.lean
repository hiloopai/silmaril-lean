module
import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Defs
public import Silmaril.Logic.Lem.Pattern.Expression.Examples.Defs
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs

namespace Silmaril.Logic.Lem.Pattern.Expression.Examples.Proofs

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
public theorem neg_eq (x : Bool) : neg x = some (!x) := by
  have parsed : Surface.parseFile negSource = Surface.parseFile negSource := rfl
  conv at parsed => rhs; cbv
  unfold neg negTerm
  rw [parsed]
  cases x <;> decide +kernel

end Silmaril.Logic.Lem.Pattern.Expression.Examples.Proofs
