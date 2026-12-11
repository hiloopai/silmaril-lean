module

public import Silmaril.Logic.Lem.ToIsabelle.Parsed.Defs
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Parsed

public section

namespace Silmaril.Logic.Lem.ToIsabelle.Parsed

/-- The actual sources link. The imported definition supplies the
pointwise equation used by the Pure proof of the named Lem lemma. -/
theorem verified : ∃ d, Elaboration.linkSources .isabelle sources = .ok d ∧ Verified d :=
  Proofs.verified

end Silmaril.Logic.Lem.ToIsabelle.Parsed
