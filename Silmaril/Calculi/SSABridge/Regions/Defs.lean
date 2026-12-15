module

public import Silmaril.Calculi.SSABridge.Defs
public import Silmaril.SSA.Isotope.Institution.Observational.Thms

/-! # Compiling Neel Krishnaswami's λ_iter to positional λSSA -/

@[expose] public section

namespace Silmaril.Calculi.SSABridge

/-- Use Silmaril's CPS compiler with the identity variable assignment.
The single external jump (label zero) carries the result. -/
def toRegion {S : SSA.Sig} {Γ : SSA.Ctx S} {A : S.Ty} {ε : SSA.Eff}
    (a : SSA.Tm S ε Γ A) : Isotope.LambdaSSA.Region (Op S) :=
  Isotope.Morphism.SSAIter.compileSingle (toIter a)

end Silmaril.Calculi.SSABridge
