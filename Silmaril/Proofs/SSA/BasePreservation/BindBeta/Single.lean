module

public import Silmaril.Proofs.SSA.BasePreservation.BindBeta.Graph
import Silmaril.SSA.RuleCorrespondence.Control

/-! The recovered body checks on the value graph. An impossible alternative
branch needs no assumptions about its syntax. -/

public section

namespace SSA.BasePreservation.BindBeta.Proofs

open Ref Nom SSA.Std BaseStructure Escape RootBeta

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {r s : RTm (model N) Γ l .reg}
  {μ : Mode} {ε : Fx} {A B : sig.Ty}

theorem step (c : Insert r s) : ValueStep s r := by
  cases c with
  | let_ v σ h =>
    have d := RegBeta.let_ v (r.subst σ)
    rw [RTm.subst₁, subst_subst, h, RuleCorrespondence.subst_identity] at d
    exact .value d trivial
  | arrow v σ h =>
    have d := ValueStep.arrow (r.subst σ) v
    rwa [RTm.subst₁, subst_subst, h, RuleCorrespondence.subst_identity] at d
  | pair v w σ h =>
    have d := RegBeta.prod v w (r.subst σ)
    rw [RTm.subst₂, subst_subst, h, RuleCorrespondence.subst_identity] at d
    exact .value d trivial
  | inl v σ s h =>
    have d := RegBeta.inl v (r.subst σ) s
    rw [RTm.subst₁, subst_subst, h, RuleCorrespondence.subst_identity] at d
    exact .value d trivial
  | inr v σ s h =>
    have d := RegBeta.inr v s (r.subst σ)
    rw [RTm.subst₁, subst_subst, h, RuleCorrespondence.subst_identity] at d
    exact .value d trivial

theorem retype (c : Insert r s) (d : Proven (.reg μ L r P ε)) : Proven (.reg μ L s P ε) := by
  cases c with
  | let_ v σ h => exact .let_ (one d h)
  | arrow v σ h =>
    have t := Der.lam (one d h)
    exact .conseq (.app t v (Fx.le_refl _)) (fun _ _ a => ⟨a, rfl⟩)
  | pair v w σ h => exact .letpair (two d h)
  | inl v σ s h =>
    refine .subEffectReg (.case (ε := ε) (ε' := Fx.one) (.conseq (one d h) ?_) (.conseq .bot ?_))
      (Fx.le_both (Fx.le_refl _) (Fx.one_le _))
    · rintro ⟨γ, x⟩ w ⟨hp, hv⟩
      simp only [Assn.inlTop, Assn.pure, Set.mem_ofPred_eq, Model.val] at hv
      exact ⟨hp, (Sum.inl.inj hv).symm⟩
    · rintro ⟨γ, x⟩ w ⟨_, hv⟩
      simp only [Assn.inrTop, Assn.pure, Set.mem_ofPred_eq, Model.val] at hv
      exact (Sum.inl_ne_inr hv).elim
  | inr v σ s h =>
    refine .subEffectReg (.case (ε := Fx.one) (ε' := ε) (.conseq .bot ?_) (.conseq (one d h) ?_))
      (Fx.le_both (Fx.one_le _) (Fx.le_refl _))
    · rintro ⟨γ, x⟩ w ⟨_, hv⟩
      simp only [Assn.inlTop, Assn.pure, Set.mem_ofPred_eq, Model.val] at hv
      exact (Sum.inr_ne_inl hv).elim
    · rintro ⟨γ, x⟩ w ⟨hp, hv⟩
      simp only [Assn.inrTop, Assn.pure, Set.mem_ofPred_eq, Model.val] at hv
      exact ⟨hp, (Sum.inr.inj hv).symm⟩

theorem expand (c : Insert r s) (d : Proven (.reg μ L r P ε)) :
    Proven (.reg μ L s P ε) ∧ Proven (.eqReg L s r P) := by
  have ds := retype c d
  exact ⟨ds, ((step c).contract ds).2⟩

end SSA.BasePreservation.BindBeta.Proofs
