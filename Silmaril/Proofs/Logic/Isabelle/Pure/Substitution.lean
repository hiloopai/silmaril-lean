module

public import Silmaril.Logic.Isabelle.Pure.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Pure

open Silmaril.Logic.HOLLight
open Silmaril.Logic.Institution.Metatheory (HolSig)
open Silmaril.Logic.Isabelle.Pure

universe u

variable {S : HolSig} {Γ Δ : List Ty} {A : Ty} {p : Formula}

theorem subst_id (p : Formula) : p.subst .bvar = p := by
  induction p <;> simp [Formula.subst, *]

theorem subst_wellFormed (hp : p.WellFormed S Γ) (σ : Nat → Tm)
    (hσ : ∀ i B, Γ[i]? = some B → B.WellFormed S.sig.tyOps → HasType S.sig Δ (σ i) B) :
    (p.subst σ).WellFormed S Δ := by
  induction p generalizing Γ Δ σ with
  | param => trivial
  | trueprop => exact HasType.subst hp σ hσ
  | eq => exact ⟨hp.1.subst σ hσ, hp.2.subst σ hσ⟩
  | imp _ _ ih₁ ih₂ | propEq _ _ ih₁ ih₂ => exact ⟨ih₁ hp.1 σ hσ, ih₂ hp.2 σ hσ⟩
  | all A _ ih =>
    refine ⟨hp.1, ih hp.2 (Tm.liftSub σ) ?_⟩
    intro i B hi hB
    cases i with
    | zero => exact .bvar hi hB
    | succ i => exact (hσ i B hi hB).weaken A

theorem instantiate_wellFormed (hp : p.WellFormed S (A :: Γ)) {t : Tm}
    (ht : HasType S.sig Γ t A) : (p.instantiate t).WellFormed S Γ := by
  refine subst_wellFormed hp (Tm.openSub t) ?_
  intro i B hi hB
  cases i with
  | zero => cases Option.some.inj hi; exact ht
  | succ i => exact .bvar hi hB

variable {M : Silmaril.Logic.Isabelle.Pure.Model.{u} S} {ρ : TypeValuation.{u}}
  {ν : FreeEnv M.object ρ} {π : Nat → Prop}

private theorem eval_subst_iff {t : Tm} (ht : HasType S.sig Γ t A) (σ : Nat → Tm)
    (η : BoundEnv M.object ρ Γ) (ξ : BoundEnv M.object ρ Δ)
    (hs : ∀ i B (hi : Γ[i]? = some B), B.WellFormed S.sig.tyOps →
      Eval M.object ρ ν ξ (σ i) B (η i B hi)) {v : Value M.object ρ A} :
    Eval M.object ρ ν ξ (t.subst σ) A v ↔ Eval M.object ρ ν η t A v := by
  refine ⟨fun hv => ?_, fun h => h.subst σ ξ hs⟩
  obtain ⟨_, hw⟩ := ht.eval_exists M.object ρ ν η
  exact (hw.subst σ ξ hs).unique hv ▸ hw

theorem holds_subst_iff (hp : p.WellFormed S Γ) (σ : Nat → Tm)
    (η : BoundEnv M.object ρ Γ) (ξ : BoundEnv M.object ρ Δ)
    (hs : ∀ i B (hi : Γ[i]? = some B), B.WellFormed S.sig.tyOps →
      Eval M.object ρ ν ξ (σ i) B (η i B hi)) :
    Holds M ρ ν π ξ (p.subst σ) ↔ Holds M ρ ν π η p := by
  induction p generalizing Γ Δ σ with
  | param => rfl
  | trueprop => exact exists_congr fun _ => and_congr_left fun _ => eval_subst_iff hp σ η ξ hs
  | eq =>
    exact exists_congr fun _ =>
      and_congr (eval_subst_iff hp.1 σ η ξ hs) (eval_subst_iff hp.2 σ η ξ hs)
  | propEq _ _ ih₁ ih₂ => exact iff_congr (ih₁ hp.1 σ η ξ hs) (ih₂ hp.2 σ η ξ hs)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ hp.1 σ η ξ hs) (ih₂ hp.2 σ η ξ hs)
  | all A _ ih =>
    refine forall_congr' fun x => ih hp.2 (Tm.liftSub σ) (η.extend x) (ξ.extend x) ?_
    intro i B hi hB
    cases i with
    | zero => cases Option.some.inj hi; exact .bvar _ rfl hB
    | succ i => exact (hs i B hi hB).weaken x

theorem holds_instantiate_iff {η : BoundEnv M.object ρ Γ} {t : Tm} {x : Value M.object ρ A}
    (hp : p.WellFormed S (A :: Γ)) (ht : Eval M.object ρ ν η t A x) :
    Holds M ρ ν π η (p.instantiate t) ↔ Holds M ρ ν π (η.extend x) p := by
  refine holds_subst_iff hp (Tm.openSub t) (η.extend x) η ?_
  intro i B hi hB
  cases i with
  | zero => cases Option.some.inj hi; exact ht
  | succ i => exact .bvar η hi hB

end Silmaril.Proofs.Logic.Isabelle.Pure
