module

public import Silmaril.Logic.Lem.ToIsabelle.Boolean.Example
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Boolean.Parsed

public section

namespace Silmaril.Logic.Lem.ToIsabelle.Boolean.Example

open Library.Boolean (Import empty ops)

/-- The exact source parses and builds. Both typed bodies are identified,
and the Isabelle proof implies the Lem assertion for every type model. -/
theorem verified : Verified registry := Proofs.verified

/-- Every successful import of Bool supplies precisely the scope used above. -/
theorem verified_import {ds} (b : Import .isabelle empty ops ds) : Verified b.registry := by
  rw [Import.registry, b.exports_eq]
  exact verified

end Silmaril.Logic.Lem.ToIsabelle.Boolean.Example
