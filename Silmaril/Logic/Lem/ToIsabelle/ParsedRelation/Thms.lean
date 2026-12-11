module

public import Silmaril.Logic.Lem.ToIsabelle.ParsedRelation.Defs
import Silmaril.Proofs.Logic.Lem.ToIsabelle.ParsedRelation

public section

namespace Silmaril.Logic.Lem.ToIsabelle.ParsedRelation

/-- The recursive step produces the reverse pair. No checked witness
exists at the diagonal test, where the Isabelle judgment is invalid. -/
theorem verified : Verified := Proofs.verified

end Silmaril.Logic.Lem.ToIsabelle.ParsedRelation
