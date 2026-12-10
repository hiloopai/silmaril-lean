module

public import Silmaril.Logic.Lem.Recursion.Targets.Defs

/-! # Simultaneous target interpretations for closed curried equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion

open Core HOL4.FromLem
variable {I : TypeModel} {n : Nat} {F : Fragment} {J : Type} {t : J → Ty n}
  (sides : (j : J) → Term F Fin.elim0 (t j) × Term F Fin.elim0 (t j)) (N : Model F)

/-- Quantify all type assignments in the two induced families. For each
separated injective HOL4 link, one model realizes all ground equations. -/
def ClosedTargets : Prop :=
  (∀ j, ToHOL.family.holds ⟨I, N⟩ (ToHOL.equation (sides j).1 (sides j).2)) ∧
  (∀ j, ToIsabelle.family.holds ⟨I, N⟩ (ToIsabelle.comparison (sides j).1 (sides j).2)) ∧
  ∀ (O : HOL4.TypeOps) (H : HOL4.Signature O) (B : Library O) (L : Link B F H),
    B.Separated → Function.Injective L.name →
    ∃ X : HOL4.Model H, HOL4.FromLem.Standard B X.families ∧ Agrees L N X ∧
      ∀ j (σ : Fin n → HOL4.Ty O 0), (HOL4.room H).Sat (.mk X)
        (.eq ((closed L (sides j).1).subst σ) ((closed L (sides j).2).subst σ))

end Silmaril.Logic.Lem.Recursion
