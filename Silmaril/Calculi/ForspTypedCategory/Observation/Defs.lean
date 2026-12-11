module

public import Silmaril.Calculi.ForspTypedCategory.Erasure.Thms
public import Silmaril.Calculi.ForspCategory.Institution.Thms

/-! # Typed calling conventions in the Forsp observational institution -/

@[expose] public section
namespace Silmaril.Calculi.ForspTypedCategory

open CategoryTheory Forsp.Reference

/-- Keep the reference alphabet and replies. Each pair of interfaces
selects an input relation and a result stack observation. -/
def stackModel (A B : Interface) : ForspCategory.Model ⟨String, Int64, Prim, rules.quote⟩ :=
  .concrete rules (Forsp.graph handler) (stackView A B)

/-- Compare output stacks on inputs with a runtime representative. -/
def SameStack {A B : Interface} (f g : A ⟶ B) : Prop :=
  ∀ z : Realization A, (semantics.map f z.point).2 = (semantics.map g z.point).2

end Silmaril.Calculi.ForspTypedCategory
