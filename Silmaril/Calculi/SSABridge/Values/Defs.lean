module

public import Silmaril.Calculi.SSABridge.Fragments.Defs
public import Silmaril.SSA.Isotope.Bridge.CaseSSA.Thms

/-! # Pure λ_iter values as λSSA expressions -/

@[expose] public section

namespace Silmaril.Calculi.SSABridge

/-- Pure terms fit directly in the λSSA expression grammar. -/
def toExpr {S : SSA.Sig} {Γ : SSA.Ctx S} {A : S.Ty} (v : SSA.Tm S .pure Γ A) :
    Isotope.LambdaSSA.Tm (Op S) :=
  Isotope.Morphism.CaseSSA.erase (toCase v)

end Silmaril.Calculi.SSABridge
