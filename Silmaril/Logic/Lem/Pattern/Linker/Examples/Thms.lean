module

public import Silmaril.Logic.Lem.Pattern.Linker.Examples.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Linker.Examples

public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Examples

/-- The standard pipeline parses, links and evaluates a two-arm match without a catch-all. -/
theorem flipped_eq : (run flipped).toOption = some [(["A", "p"], true)] := Proofs.flipped_eq

end Silmaril.Logic.Lem.Pattern.Linker.Examples
