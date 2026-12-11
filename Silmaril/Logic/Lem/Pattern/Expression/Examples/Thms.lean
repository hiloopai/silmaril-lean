module

public import Silmaril.Logic.Lem.Pattern.Expression.Examples.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Examples

public section
namespace Silmaril.Logic.Lem.Pattern.Expression.Examples

/-- Includes parsing, type checking, coverage, compilation and evaluation. -/
theorem neg_eq (x : Bool) : neg x = some (!x) := Proofs.neg_eq x

end Silmaril.Logic.Lem.Pattern.Expression.Examples
