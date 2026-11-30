module

public import Silmaril.Logic.Halting.Hets.Unsorted.Defs
import Silmaril.Proofs.Logic.Halting.Hets.Unsorted

@[expose] public section

namespace Silmaril.Logic.Halting.Hets.Unsorted

open CategoryTheory Institution Institution.Examples

theorem satisfaction {P : Type} (M : UFOL.Structure (signature P)) (φ : PL.Formula P) :
    (sentence φ).Holds M ↔ φ.eval (valuation M) :=
  Proofs.Logic.Halting.Hets.Unsorted.satisfaction M φ

/-- Satisfaction in the designated nullary fragment is exactly valuation semantics. -/
def corridor (P : Type) : PL.room P ⟶ UFOL.room (signature P) :=
  ⟨sentence, models P, satisfaction⟩

end Silmaril.Logic.Halting.Hets.Unsorted
