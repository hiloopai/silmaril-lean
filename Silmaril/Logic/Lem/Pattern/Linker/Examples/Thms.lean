module

public import Silmaril.Logic.Lem.Pattern.Linker.Examples.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Linker.Examples

public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Examples

/-- Includes parsing, two simultaneous definitions, coverage and evaluation. -/
theorem pairMatch_eq : (run pairMatch).toOption = some [(["A", "p"], true)] := Proofs.pairMatch_eq

end Silmaril.Logic.Lem.Pattern.Linker.Examples
