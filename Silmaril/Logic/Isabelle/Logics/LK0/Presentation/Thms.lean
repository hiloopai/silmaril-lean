module

public import Silmaril.Logic.Isabelle.Logics.LK0.Presentation.Defs

public section

namespace Silmaril.Logic.Isabelle.Logics.LK0

universe u

theorem axioms_ne_bot : axioms ≠ ⊥ :=
  Ground.rules_ne_bot sentence (D := FirstOrder.system)
    (FirstOrder.Step.refl (k := 1) [] [] [] (.var 0) [])

theorem modelExpansive : fromNative.{u}.ModelExpansive :=
  Ground.modelExpansive FirstOrder.system FirstOrder.code

theorem derives_iff (γ : List FirstOrder.Judgment) (j : FirstOrder.Judgment) :
    FirstOrder.system.derives γ j ↔
      (logic.{0} axioms).Derives Ground.signature (sentence '' {p | p ∈ γ}) (sentence j) :=
  Ground.derives_iff FirstOrder.system FirstOrder.code γ j

end Silmaril.Logic.Isabelle.Logics.LK0
