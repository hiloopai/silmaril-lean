module

public import Silmaril.Logic.Lem.Elaboration.Examples.Defs
import Silmaril.Proofs.Logic.Lem.Elaboration.Examples

public section
namespace Silmaril.Logic.Lem.Elaboration.Examples

/-- The source texts link successfully and their actual named assertions
admit the computation and internal HOL proof in `Assertions`. -/
theorem verified : ∃ d, linkSources .hol sources = .ok d ∧ Assertions d :=
  Proofs.verified

end Silmaril.Logic.Lem.Elaboration.Examples
