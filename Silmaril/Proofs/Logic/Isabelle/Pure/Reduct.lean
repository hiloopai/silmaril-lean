module

public import Silmaril.Logic.Isabelle.Pure.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Pure

open Silmaril.Logic.HOLLight Silmaril.Logic.Institution.Metatheory
open Silmaril.Logic.Isabelle.Pure

universe u

variable {S T : HolSig} (h : S ≤ T) {Γ : List Ty} {p : Formula}

include h in
theorem wellFormed_of_le (hp : p.WellFormed S Γ) : p.WellFormed T Γ := by
  induction p generalizing Γ with
  | param => trivial
  | trueprop => exact HOL.hasType_of_le h hp
  | eq => exact ⟨HOL.hasType_of_le h hp.1, HOL.hasType_of_le h hp.2⟩
  | propEq _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => exact ⟨ih₁ hp.1, ih₂ hp.2⟩
  | all _ _ ih => exact ⟨HOL.Ty.wellFormed_of_prefix h.1 hp.1, ih hp.2⟩

theorem holds_reduct_iff (M : Silmaril.Logic.Isabelle.Pure.Model.{u} T)
    (ρ : TypeValuation.{u}) (ν : FreeEnv M.object ρ) (π : Nat → Prop)
    (η : BoundEnv M.object ρ Γ) (hp : p.WellFormed S Γ) :
    Holds (M.reduct h) ρ ν π η p ↔ Holds M ρ ν π η p := by
  induction p generalizing Γ with
  | param => rfl
  | trueprop => exact exists_congr fun _ => and_congr_left fun _ => HOL.eval_reduct_iff h _ hp
  | eq =>
    exact exists_congr fun _ =>
      and_congr (HOL.eval_reduct_iff h _ hp.1) (HOL.eval_reduct_iff h _ hp.2)
  | propEq _ _ ih₁ ih₂ => exact iff_congr (ih₁ η hp.1) (ih₂ η hp.2)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ η hp.1) (ih₂ η hp.2)
  | all _ _ ih => exact forall_congr' fun x => ih (η.extend x) hp.2

end Silmaril.Proofs.Logic.Isabelle.Pure
