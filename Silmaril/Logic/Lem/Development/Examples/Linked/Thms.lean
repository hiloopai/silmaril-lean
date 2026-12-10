module

public import Silmaril.Logic.Lem.Development.Examples.Linked.Defs
import Silmaril.Proofs.Logic.Lem.Development.Linked

/-! # Borrowing a proof using the equation of a named source definition -/

public section

namespace Silmaril.Logic.Lem.Development.Examples.Linked

/-- Parsing and name lookup are checked on the original text. The proof
for the linked file uses HOL equality modus ponens with the defining law. -/
theorem verified : ∃ fs d, Elaboration.parseSources sources = .ok fs ∧
    Elaboration.build .hol registry Open.imports fs.length fs = .ok d ∧ Claims d :=
  Proofs.verified

end Silmaril.Logic.Lem.Development.Examples.Linked
