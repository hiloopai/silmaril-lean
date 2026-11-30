module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Assembly.Thms
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.GeneratedSpecialization.Defs

/-! # Fill the canonical native field from the native comparison -/

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Native

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType}

/-- The canonical dispatcher takes the same native witnesses at their
canonical lowerings. -/
theorem dispatcherRemainder :
    GeneratedSpecialization.Remainder Γ := by
  refine ⟨?_⟩
  intro n β A γ ρ a b da db witness
  exact compares_imported da db witness γ ρ

end Silmaril.Isotope.BrookesLetParIter.Divergence.Native
