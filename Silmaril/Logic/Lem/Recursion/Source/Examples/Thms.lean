module

public import Silmaril.Logic.Lem.Recursion.Source.Examples.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.SourceExample

public section

namespace Silmaril.Logic.Lem.Recursion.Source.Examples

/-- Parsing, checking and linking succeed. The claimed proposition is
false in the resulting model, despite the function's termination. -/
theorem verified :
    ∃ d, linked = .ok d ∧ Occurrence d.inputs ∧
      ∃ c, d.development.claim? ["All", "p"] = some c ∧ c.run = false :=
  Proofs.verified

end Silmaril.Logic.Lem.Recursion.Source.Examples
