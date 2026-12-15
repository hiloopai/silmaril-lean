module

public import Silmaril.SSA.Krishnaswami.EEC.SubstLemmas.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/SubstLemmas.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section


namespace SSA

namespace EEC

variable {S : Sig}

mutual
theorem Val.proof_ren_id : ∀ {Γ : Ctx S}  {A : VTy S.Base} (v : Val S Γ A),
    v.ren (Ren.id Γ) = v
  | _, _, .var x => rfl
  | _, _, .unit => by
    simp only [Val.ren]
  | _, _, .pair v w => by
    simp only [Val.ren, Val.proof_ren_id v, Val.proof_ren_id w]
  | _, _, .pop p v => by
    simp only [Val.ren, Val.proof_ren_id v]
  | _, _, .inl v => by
    simp only [Val.ren, Val.proof_ren_id v]
  | _, _, .inr v => by
    simp only [Val.ren, Val.proof_ren_id v]
  | _, _, .llam t => by
    simp only [Val.ren, Cmp.proof_ren_id t]
  | _, _, .let_ v w => by
    simp only [Val.ren, Ren.lift_id, Val.proof_ren_id v, Val.proof_ren_id w]
  | _, _, .letpair v w => by
    simp only [Val.ren, Ren.lift_id, Val.proof_ren_id v, Val.proof_ren_id w]
  | _, _, .case v w₁ w₂ => by
    simp only [Val.ren, Ren.lift_id, Val.proof_ren_id v, Val.proof_ren_id w₁, Val.proof_ren_id w₂]
  | _, _, .abort v => by
    simp only [Val.ren, Val.proof_ren_id v]
theorem Cmp.proof_ren_id : ∀ {Γ : Ctx S}  {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ P),
    t.ren (Ren.id Γ) = t
  | _, _, _, .let_ v t => by
    simp only [Cmp.ren, Ren.lift_id, Val.proof_ren_id v, Cmp.proof_ren_id t]
  | _, _, _, .letpair v t => by
    simp only [Cmp.ren, Ren.lift_id, Val.proof_ren_id v, Cmp.proof_ren_id t]
  | _, _, _, .case v t₁ t₂ => by
    simp only [Cmp.ren, Ren.lift_id, Val.proof_ren_id v, Cmp.proof_ren_id t₁, Cmp.proof_ren_id t₂]
  | _, _, _, .abort v => by
    simp only [Cmp.ren, Val.proof_ren_id v]
  | _, _, _, .stoup => by
    simp only [Cmp.ren]
  | _, _, _, .lapp v t => by
    simp only [Cmp.ren, Val.proof_ren_id v, Cmp.proof_ren_id t]
  | _, _, _, .slet t u => by
    simp only [Cmp.ren, Cmp.proof_ren_id t, Cmp.proof_ren_id u]
  | _, _, _, .star => by
    simp only [Cmp.ren]
  | _, _, _, .letstar t u => by
    simp only [Cmp.ren, Cmp.proof_ren_id t, Cmp.proof_ren_id u]
  | _, _, _, .tens v t => by
    simp only [Cmp.ren, Val.proof_ren_id v, Cmp.proof_ren_id t]
  | _, _, _, .lettens t u => by
    simp only [Cmp.ren, Ren.lift_id, Cmp.proof_ren_id t, Cmp.proof_ren_id u]
  | _, _, _, .lam t => by
    simp only [Cmp.ren, Ren.lift_id, Cmp.proof_ren_id t]
  | _, _, _, .app t v => by
    simp only [Cmp.ren, Cmp.proof_ren_id t, Val.proof_ren_id v]
  | _, _, _, .pair t u => by
    simp only [Cmp.ren, Cmp.proof_ren_id t, Cmp.proof_ren_id u]
  | _, _, _, .fst t => by
    simp only [Cmp.ren, Cmp.proof_ren_id t]
  | _, _, _, .snd t => by
    simp only [Cmp.ren, Cmp.proof_ren_id t]
  | _, _, _, .top => by
    simp only [Cmp.ren]
  | _, _, _, .inl t => by
    simp only [Cmp.ren, Cmp.proof_ren_id t]
  | _, _, _, .inr t => by
    simp only [Cmp.ren, Cmp.proof_ren_id t]
  | _, _, _, .match_ t u₁ u₂ => by
    simp only [Cmp.ren, Cmp.proof_ren_id t, Cmp.proof_ren_id u₁, Cmp.proof_ren_id u₂]
  | _, _, _, .absurd t => by
    simp only [Cmp.ren, Cmp.proof_ren_id t]
  | _, _, _, .opd f v => by
    simp only [Cmp.ren, Val.proof_ren_id v]
  | _, _, _, .opl f v t => by
    simp only [Cmp.ren, Val.proof_ren_id v, Cmp.proof_ren_id t]
  | _, _, _, .iter s t => by
    simp only [Cmp.ren, Cmp.proof_ren_id s, Cmp.proof_ren_id t]
  | _, _, _, .fix s t => by
    simp only [Cmp.ren, Cmp.proof_ren_id s, Cmp.proof_ren_id t]
end

mutual
theorem Val.proof_ren_ren : ∀ {Γ : Ctx S} {Γ' Γ'' : Ctx S} (ρ : Ren Γ Γ') (ρ' : Ren Γ' Γ'') {A : VTy S.Base} (v : Val S Γ A),
    (v.ren ρ).ren ρ' = v.ren (ρ.comp ρ')
  | _, _, _, ρ, ρ', _, .var x => rfl
  | _, _, _, ρ, ρ', _, .unit => by
    simp only [Val.ren]
  | _, _, _, ρ, ρ', _, .pair v w => by
    simp only [Val.ren, Val.proof_ren_ren ρ ρ' v, Val.proof_ren_ren ρ ρ' w]
  | _, _, _, ρ, ρ', _, .pop p v => by
    simp only [Val.ren, Val.proof_ren_ren ρ ρ' v]
  | _, _, _, ρ, ρ', _, .inl v => by
    simp only [Val.ren, Val.proof_ren_ren ρ ρ' v]
  | _, _, _, ρ, ρ', _, .inr v => by
    simp only [Val.ren, Val.proof_ren_ren ρ ρ' v]
  | _, _, _, ρ, ρ', _, .llam t => by
    simp only [Val.ren, Cmp.proof_ren_ren ρ ρ' t]
  | _, _, _, ρ, ρ', _, .let_ v w => by
    simp only [Val.ren, Ren.lift_comp, Val.proof_ren_ren ρ ρ' v, Val.proof_ren_ren ρ.lift ρ'.lift w]
  | _, _, _, ρ, ρ', _, .letpair v w => by
    simp only [Val.ren, Ren.lift_comp, Val.proof_ren_ren ρ ρ' v, Val.proof_ren_ren ρ.lift.lift ρ'.lift.lift w]
  | _, _, _, ρ, ρ', _, .case v w₁ w₂ => by
    simp only [Val.ren, Ren.lift_comp, Val.proof_ren_ren ρ ρ' v, Val.proof_ren_ren ρ.lift ρ'.lift w₁, Val.proof_ren_ren ρ.lift ρ'.lift w₂]
  | _, _, _, ρ, ρ', _, .abort v => by
    simp only [Val.ren, Val.proof_ren_ren ρ ρ' v]
theorem Cmp.proof_ren_ren : ∀ {Γ : Ctx S} {Γ' Γ'' : Ctx S} (ρ : Ren Γ Γ') (ρ' : Ren Γ' Γ'') {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ P),
    (t.ren ρ).ren ρ' = t.ren (ρ.comp ρ')
  | _, _, _, ρ, ρ', _, _, .let_ v t => by
    simp only [Cmp.ren, Ren.lift_comp, Val.proof_ren_ren ρ ρ' v, Cmp.proof_ren_ren ρ.lift ρ'.lift t]
  | _, _, _, ρ, ρ', _, _, .letpair v t => by
    simp only [Cmp.ren, Ren.lift_comp, Val.proof_ren_ren ρ ρ' v, Cmp.proof_ren_ren ρ.lift.lift ρ'.lift.lift t]
  | _, _, _, ρ, ρ', _, _, .case v t₁ t₂ => by
    simp only [Cmp.ren, Ren.lift_comp, Val.proof_ren_ren ρ ρ' v, Cmp.proof_ren_ren ρ.lift ρ'.lift t₁, Cmp.proof_ren_ren ρ.lift ρ'.lift t₂]
  | _, _, _, ρ, ρ', _, _, .abort v => by
    simp only [Cmp.ren, Val.proof_ren_ren ρ ρ' v]
  | _, _, _, ρ, ρ', _, _, .stoup => by
    simp only [Cmp.ren]
  | _, _, _, ρ, ρ', _, _, .lapp v t => by
    simp only [Cmp.ren, Val.proof_ren_ren ρ ρ' v, Cmp.proof_ren_ren ρ ρ' t]
  | _, _, _, ρ, ρ', _, _, .slet t u => by
    simp only [Cmp.ren, Cmp.proof_ren_ren ρ ρ' t, Cmp.proof_ren_ren ρ ρ' u]
  | _, _, _, ρ, ρ', _, _, .star => by
    simp only [Cmp.ren]
  | _, _, _, ρ, ρ', _, _, .letstar t u => by
    simp only [Cmp.ren, Cmp.proof_ren_ren ρ ρ' t, Cmp.proof_ren_ren ρ ρ' u]
  | _, _, _, ρ, ρ', _, _, .tens v t => by
    simp only [Cmp.ren, Val.proof_ren_ren ρ ρ' v, Cmp.proof_ren_ren ρ ρ' t]
  | _, _, _, ρ, ρ', _, _, .lettens t u => by
    simp only [Cmp.ren, Ren.lift_comp, Cmp.proof_ren_ren ρ ρ' t, Cmp.proof_ren_ren ρ.lift ρ'.lift u]
  | _, _, _, ρ, ρ', _, _, .lam t => by
    simp only [Cmp.ren, Ren.lift_comp, Cmp.proof_ren_ren ρ.lift ρ'.lift t]
  | _, _, _, ρ, ρ', _, _, .app t v => by
    simp only [Cmp.ren, Cmp.proof_ren_ren ρ ρ' t, Val.proof_ren_ren ρ ρ' v]
  | _, _, _, ρ, ρ', _, _, .pair t u => by
    simp only [Cmp.ren, Cmp.proof_ren_ren ρ ρ' t, Cmp.proof_ren_ren ρ ρ' u]
  | _, _, _, ρ, ρ', _, _, .fst t => by
    simp only [Cmp.ren, Cmp.proof_ren_ren ρ ρ' t]
  | _, _, _, ρ, ρ', _, _, .snd t => by
    simp only [Cmp.ren, Cmp.proof_ren_ren ρ ρ' t]
  | _, _, _, ρ, ρ', _, _, .top => by
    simp only [Cmp.ren]
  | _, _, _, ρ, ρ', _, _, .inl t => by
    simp only [Cmp.ren, Cmp.proof_ren_ren ρ ρ' t]
  | _, _, _, ρ, ρ', _, _, .inr t => by
    simp only [Cmp.ren, Cmp.proof_ren_ren ρ ρ' t]
  | _, _, _, ρ, ρ', _, _, .match_ t u₁ u₂ => by
    simp only [Cmp.ren, Cmp.proof_ren_ren ρ ρ' t, Cmp.proof_ren_ren ρ ρ' u₁, Cmp.proof_ren_ren ρ ρ' u₂]
  | _, _, _, ρ, ρ', _, _, .absurd t => by
    simp only [Cmp.ren, Cmp.proof_ren_ren ρ ρ' t]
  | _, _, _, ρ, ρ', _, _, .opd f v => by
    simp only [Cmp.ren, Val.proof_ren_ren ρ ρ' v]
  | _, _, _, ρ, ρ', _, _, .opl f v t => by
    simp only [Cmp.ren, Val.proof_ren_ren ρ ρ' v, Cmp.proof_ren_ren ρ ρ' t]
  | _, _, _, ρ, ρ', _, _, .iter s t => by
    simp only [Cmp.ren, Cmp.proof_ren_ren ρ ρ' s, Cmp.proof_ren_ren ρ ρ' t]
  | _, _, _, ρ, ρ', _, _, .fix s t => by
    simp only [Cmp.ren, Cmp.proof_ren_ren ρ ρ' s, Cmp.proof_ren_ren ρ ρ' t]
end

theorem Ren.proof_lift_thenSubst {Γ Γ' Γ'' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ')
    (σ : Subst Γ' Γ'') : (ρ.thenSubst σ).lift (A := A) = ρ.lift.thenSubst σ.lift := by
  funext B x; cases x <;> rfl

mutual
theorem Val.proof_subst_ren : ∀ {Γ : Ctx S} {Γ' Γ'' : Ctx S} (ρ : Ren Γ Γ') (σ : Subst Γ' Γ'') {A : VTy S.Base} (v : Val S Γ A),
    (v.ren ρ).subst σ = v.subst (ρ.thenSubst σ)
  | _, _, _, ρ, σ, _, .var x => rfl
  | _, _, _, ρ, σ, _, .unit => by
    simp only [Val.ren, Val.subst]
  | _, _, _, ρ, σ, _, .pair v w => by
    simp only [Val.ren, Val.subst, Val.proof_subst_ren ρ σ v, Val.proof_subst_ren ρ σ w]
  | _, _, _, ρ, σ, _, .pop p v => by
    simp only [Val.ren, Val.subst, Val.proof_subst_ren ρ σ v]
  | _, _, _, ρ, σ, _, .inl v => by
    simp only [Val.ren, Val.subst, Val.proof_subst_ren ρ σ v]
  | _, _, _, ρ, σ, _, .inr v => by
    simp only [Val.ren, Val.subst, Val.proof_subst_ren ρ σ v]
  | _, _, _, ρ, σ, _, .llam t => by
    simp only [Val.ren, Val.subst, Cmp.proof_subst_ren ρ σ t]
  | _, _, _, ρ, σ, _, .let_ v w => by
    simp only [Val.ren, Val.subst, Ren.proof_lift_thenSubst, Val.proof_subst_ren ρ σ v, Val.proof_subst_ren ρ.lift σ.lift w]
  | _, _, _, ρ, σ, _, .letpair v w => by
    simp only [Val.ren, Val.subst, Ren.proof_lift_thenSubst, Val.proof_subst_ren ρ σ v, Val.proof_subst_ren ρ.lift.lift σ.lift.lift w]
  | _, _, _, ρ, σ, _, .case v w₁ w₂ => by
    simp only [Val.ren, Val.subst, Ren.proof_lift_thenSubst, Val.proof_subst_ren ρ σ v, Val.proof_subst_ren ρ.lift σ.lift w₁, Val.proof_subst_ren ρ.lift σ.lift w₂]
  | _, _, _, ρ, σ, _, .abort v => by
    simp only [Val.ren, Val.subst, Val.proof_subst_ren ρ σ v]
theorem Cmp.proof_subst_ren : ∀ {Γ : Ctx S} {Γ' Γ'' : Ctx S} (ρ : Ren Γ Γ') (σ : Subst Γ' Γ'') {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ P),
    (t.ren ρ).subst σ = t.subst (ρ.thenSubst σ)
  | _, _, _, ρ, σ, _, _, .let_ v t => by
    simp only [Cmp.ren, Cmp.subst, Ren.proof_lift_thenSubst, Val.proof_subst_ren ρ σ v, Cmp.proof_subst_ren ρ.lift σ.lift t]
  | _, _, _, ρ, σ, _, _, .letpair v t => by
    simp only [Cmp.ren, Cmp.subst, Ren.proof_lift_thenSubst, Val.proof_subst_ren ρ σ v, Cmp.proof_subst_ren ρ.lift.lift σ.lift.lift t]
  | _, _, _, ρ, σ, _, _, .case v t₁ t₂ => by
    simp only [Cmp.ren, Cmp.subst, Ren.proof_lift_thenSubst, Val.proof_subst_ren ρ σ v, Cmp.proof_subst_ren ρ.lift σ.lift t₁, Cmp.proof_subst_ren ρ.lift σ.lift t₂]
  | _, _, _, ρ, σ, _, _, .abort v => by
    simp only [Cmp.ren, Cmp.subst, Val.proof_subst_ren ρ σ v]
  | _, _, _, ρ, σ, _, _, .stoup => by
    simp only [Cmp.ren, Cmp.subst]
  | _, _, _, ρ, σ, _, _, .lapp v t => by
    simp only [Cmp.ren, Cmp.subst, Val.proof_subst_ren ρ σ v, Cmp.proof_subst_ren ρ σ t]
  | _, _, _, ρ, σ, _, _, .slet t u => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_subst_ren ρ σ t, Cmp.proof_subst_ren ρ σ u]
  | _, _, _, ρ, σ, _, _, .star => by
    simp only [Cmp.ren, Cmp.subst]
  | _, _, _, ρ, σ, _, _, .letstar t u => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_subst_ren ρ σ t, Cmp.proof_subst_ren ρ σ u]
  | _, _, _, ρ, σ, _, _, .tens v t => by
    simp only [Cmp.ren, Cmp.subst, Val.proof_subst_ren ρ σ v, Cmp.proof_subst_ren ρ σ t]
  | _, _, _, ρ, σ, _, _, .lettens t u => by
    simp only [Cmp.ren, Cmp.subst, Ren.proof_lift_thenSubst, Cmp.proof_subst_ren ρ σ t, Cmp.proof_subst_ren ρ.lift σ.lift u]
  | _, _, _, ρ, σ, _, _, .lam t => by
    simp only [Cmp.ren, Cmp.subst, Ren.proof_lift_thenSubst, Cmp.proof_subst_ren ρ.lift σ.lift t]
  | _, _, _, ρ, σ, _, _, .app t v => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_subst_ren ρ σ t, Val.proof_subst_ren ρ σ v]
  | _, _, _, ρ, σ, _, _, .pair t u => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_subst_ren ρ σ t, Cmp.proof_subst_ren ρ σ u]
  | _, _, _, ρ, σ, _, _, .fst t => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_subst_ren ρ σ t]
  | _, _, _, ρ, σ, _, _, .snd t => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_subst_ren ρ σ t]
  | _, _, _, ρ, σ, _, _, .top => by
    simp only [Cmp.ren, Cmp.subst]
  | _, _, _, ρ, σ, _, _, .inl t => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_subst_ren ρ σ t]
  | _, _, _, ρ, σ, _, _, .inr t => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_subst_ren ρ σ t]
  | _, _, _, ρ, σ, _, _, .match_ t u₁ u₂ => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_subst_ren ρ σ t, Cmp.proof_subst_ren ρ σ u₁, Cmp.proof_subst_ren ρ σ u₂]
  | _, _, _, ρ, σ, _, _, .absurd t => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_subst_ren ρ σ t]
  | _, _, _, ρ, σ, _, _, .opd f v => by
    simp only [Cmp.ren, Cmp.subst, Val.proof_subst_ren ρ σ v]
  | _, _, _, ρ, σ, _, _, .opl f v t => by
    simp only [Cmp.ren, Cmp.subst, Val.proof_subst_ren ρ σ v, Cmp.proof_subst_ren ρ σ t]
  | _, _, _, ρ, σ, _, _, .iter s t => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_subst_ren ρ σ s, Cmp.proof_subst_ren ρ σ t]
  | _, _, _, ρ, σ, _, _, .fix s t => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_subst_ren ρ σ s, Cmp.proof_subst_ren ρ σ t]
end

theorem Subst.proof_lift_thenRen {Γ Γ' Γ'' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ')
    (ρ : Ren Γ' Γ'') : (σ.thenRen ρ).lift (A := A) = σ.lift.thenRen ρ.lift := by
  funext B x
  cases x with
  | z => rfl
  | s x =>
    show ((σ x).ren ρ).ren Ren.wk = ((σ x).ren Ren.wk).ren ρ.lift
    rw [Val.proof_ren_ren, Val.proof_ren_ren]; rfl

mutual
theorem Val.proof_ren_subst : ∀ {Γ : Ctx S} {Γ' Γ'' : Ctx S} (σ : Subst Γ Γ') (ρ : Ren Γ' Γ'') {A : VTy S.Base} (v : Val S Γ A),
    (v.subst σ).ren ρ = v.subst (σ.thenRen ρ)
  | _, _, _, σ, ρ, _, .var x => rfl
  | _, _, _, σ, ρ, _, .unit => by
    simp only [Val.ren, Val.subst]
  | _, _, _, σ, ρ, _, .pair v w => by
    simp only [Val.ren, Val.subst, Val.proof_ren_subst σ ρ v, Val.proof_ren_subst σ ρ w]
  | _, _, _, σ, ρ, _, .pop p v => by
    simp only [Val.ren, Val.subst, Val.proof_ren_subst σ ρ v]
  | _, _, _, σ, ρ, _, .inl v => by
    simp only [Val.ren, Val.subst, Val.proof_ren_subst σ ρ v]
  | _, _, _, σ, ρ, _, .inr v => by
    simp only [Val.ren, Val.subst, Val.proof_ren_subst σ ρ v]
  | _, _, _, σ, ρ, _, .llam t => by
    simp only [Val.ren, Val.subst, Cmp.proof_ren_subst σ ρ t]
  | _, _, _, σ, ρ, _, .let_ v w => by
    simp only [Val.ren, Val.subst, Subst.proof_lift_thenRen, Val.proof_ren_subst σ ρ v, Val.proof_ren_subst σ.lift ρ.lift w]
  | _, _, _, σ, ρ, _, .letpair v w => by
    simp only [Val.ren, Val.subst, Subst.proof_lift_thenRen, Val.proof_ren_subst σ ρ v, Val.proof_ren_subst σ.lift.lift ρ.lift.lift w]
  | _, _, _, σ, ρ, _, .case v w₁ w₂ => by
    simp only [Val.ren, Val.subst, Subst.proof_lift_thenRen, Val.proof_ren_subst σ ρ v, Val.proof_ren_subst σ.lift ρ.lift w₁, Val.proof_ren_subst σ.lift ρ.lift w₂]
  | _, _, _, σ, ρ, _, .abort v => by
    simp only [Val.ren, Val.subst, Val.proof_ren_subst σ ρ v]
theorem Cmp.proof_ren_subst : ∀ {Γ : Ctx S} {Γ' Γ'' : Ctx S} (σ : Subst Γ Γ') (ρ : Ren Γ' Γ'') {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ P),
    (t.subst σ).ren ρ = t.subst (σ.thenRen ρ)
  | _, _, _, σ, ρ, _, _, .let_ v t => by
    simp only [Cmp.ren, Cmp.subst, Subst.proof_lift_thenRen, Val.proof_ren_subst σ ρ v, Cmp.proof_ren_subst σ.lift ρ.lift t]
  | _, _, _, σ, ρ, _, _, .letpair v t => by
    simp only [Cmp.ren, Cmp.subst, Subst.proof_lift_thenRen, Val.proof_ren_subst σ ρ v, Cmp.proof_ren_subst σ.lift.lift ρ.lift.lift t]
  | _, _, _, σ, ρ, _, _, .case v t₁ t₂ => by
    simp only [Cmp.ren, Cmp.subst, Subst.proof_lift_thenRen, Val.proof_ren_subst σ ρ v, Cmp.proof_ren_subst σ.lift ρ.lift t₁, Cmp.proof_ren_subst σ.lift ρ.lift t₂]
  | _, _, _, σ, ρ, _, _, .abort v => by
    simp only [Cmp.ren, Cmp.subst, Val.proof_ren_subst σ ρ v]
  | _, _, _, σ, ρ, _, _, .stoup => by
    simp only [Cmp.ren, Cmp.subst]
  | _, _, _, σ, ρ, _, _, .lapp v t => by
    simp only [Cmp.ren, Cmp.subst, Val.proof_ren_subst σ ρ v, Cmp.proof_ren_subst σ ρ t]
  | _, _, _, σ, ρ, _, _, .slet t u => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_ren_subst σ ρ t, Cmp.proof_ren_subst σ ρ u]
  | _, _, _, σ, ρ, _, _, .star => by
    simp only [Cmp.ren, Cmp.subst]
  | _, _, _, σ, ρ, _, _, .letstar t u => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_ren_subst σ ρ t, Cmp.proof_ren_subst σ ρ u]
  | _, _, _, σ, ρ, _, _, .tens v t => by
    simp only [Cmp.ren, Cmp.subst, Val.proof_ren_subst σ ρ v, Cmp.proof_ren_subst σ ρ t]
  | _, _, _, σ, ρ, _, _, .lettens t u => by
    simp only [Cmp.ren, Cmp.subst, Subst.proof_lift_thenRen, Cmp.proof_ren_subst σ ρ t, Cmp.proof_ren_subst σ.lift ρ.lift u]
  | _, _, _, σ, ρ, _, _, .lam t => by
    simp only [Cmp.ren, Cmp.subst, Subst.proof_lift_thenRen, Cmp.proof_ren_subst σ.lift ρ.lift t]
  | _, _, _, σ, ρ, _, _, .app t v => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_ren_subst σ ρ t, Val.proof_ren_subst σ ρ v]
  | _, _, _, σ, ρ, _, _, .pair t u => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_ren_subst σ ρ t, Cmp.proof_ren_subst σ ρ u]
  | _, _, _, σ, ρ, _, _, .fst t => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_ren_subst σ ρ t]
  | _, _, _, σ, ρ, _, _, .snd t => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_ren_subst σ ρ t]
  | _, _, _, σ, ρ, _, _, .top => by
    simp only [Cmp.ren, Cmp.subst]
  | _, _, _, σ, ρ, _, _, .inl t => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_ren_subst σ ρ t]
  | _, _, _, σ, ρ, _, _, .inr t => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_ren_subst σ ρ t]
  | _, _, _, σ, ρ, _, _, .match_ t u₁ u₂ => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_ren_subst σ ρ t, Cmp.proof_ren_subst σ ρ u₁, Cmp.proof_ren_subst σ ρ u₂]
  | _, _, _, σ, ρ, _, _, .absurd t => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_ren_subst σ ρ t]
  | _, _, _, σ, ρ, _, _, .opd f v => by
    simp only [Cmp.ren, Cmp.subst, Val.proof_ren_subst σ ρ v]
  | _, _, _, σ, ρ, _, _, .opl f v t => by
    simp only [Cmp.ren, Cmp.subst, Val.proof_ren_subst σ ρ v, Cmp.proof_ren_subst σ ρ t]
  | _, _, _, σ, ρ, _, _, .iter s t => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_ren_subst σ ρ s, Cmp.proof_ren_subst σ ρ t]
  | _, _, _, σ, ρ, _, _, .fix s t => by
    simp only [Cmp.ren, Cmp.subst, Cmp.proof_ren_subst σ ρ s, Cmp.proof_ren_subst σ ρ t]
end

theorem Subst.proof_lift_comp {Γ Γ' Γ'' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ')
    (τ : Subst Γ' Γ'') : (σ.comp τ).lift (A := A) = σ.lift.comp τ.lift := by
  funext B x
  cases x with
  | z => rfl
  | s x =>
    show ((σ x).subst τ).ren Ren.wk = ((σ x).ren Ren.wk).subst τ.lift
    rw [Val.proof_ren_subst, Val.proof_subst_ren]; rfl

mutual
theorem Val.proof_subst_subst : ∀ {Γ : Ctx S} {Γ' Γ'' : Ctx S} (σ : Subst Γ Γ') (τ : Subst Γ' Γ'') {A : VTy S.Base} (v : Val S Γ A),
    (v.subst σ).subst τ = v.subst (σ.comp τ)
  | _, _, _, σ, τ, _, .var x => rfl
  | _, _, _, σ, τ, _, .unit => by
    simp only [Val.subst]
  | _, _, _, σ, τ, _, .pair v w => by
    simp only [Val.subst, Val.proof_subst_subst σ τ v, Val.proof_subst_subst σ τ w]
  | _, _, _, σ, τ, _, .pop p v => by
    simp only [Val.subst, Val.proof_subst_subst σ τ v]
  | _, _, _, σ, τ, _, .inl v => by
    simp only [Val.subst, Val.proof_subst_subst σ τ v]
  | _, _, _, σ, τ, _, .inr v => by
    simp only [Val.subst, Val.proof_subst_subst σ τ v]
  | _, _, _, σ, τ, _, .llam t => by
    simp only [Val.subst, Cmp.proof_subst_subst σ τ t]
  | _, _, _, σ, τ, _, .let_ v w => by
    simp only [Val.subst, Subst.proof_lift_comp, Val.proof_subst_subst σ τ v, Val.proof_subst_subst σ.lift τ.lift w]
  | _, _, _, σ, τ, _, .letpair v w => by
    simp only [Val.subst, Subst.proof_lift_comp, Val.proof_subst_subst σ τ v, Val.proof_subst_subst σ.lift.lift τ.lift.lift w]
  | _, _, _, σ, τ, _, .case v w₁ w₂ => by
    simp only [Val.subst, Subst.proof_lift_comp, Val.proof_subst_subst σ τ v, Val.proof_subst_subst σ.lift τ.lift w₁, Val.proof_subst_subst σ.lift τ.lift w₂]
  | _, _, _, σ, τ, _, .abort v => by
    simp only [Val.subst, Val.proof_subst_subst σ τ v]
theorem Cmp.proof_subst_subst : ∀ {Γ : Ctx S} {Γ' Γ'' : Ctx S} (σ : Subst Γ Γ') (τ : Subst Γ' Γ'') {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ P),
    (t.subst σ).subst τ = t.subst (σ.comp τ)
  | _, _, _, σ, τ, _, _, .let_ v t => by
    simp only [Cmp.subst, Subst.proof_lift_comp, Val.proof_subst_subst σ τ v, Cmp.proof_subst_subst σ.lift τ.lift t]
  | _, _, _, σ, τ, _, _, .letpair v t => by
    simp only [Cmp.subst, Subst.proof_lift_comp, Val.proof_subst_subst σ τ v, Cmp.proof_subst_subst σ.lift.lift τ.lift.lift t]
  | _, _, _, σ, τ, _, _, .case v t₁ t₂ => by
    simp only [Cmp.subst, Subst.proof_lift_comp, Val.proof_subst_subst σ τ v, Cmp.proof_subst_subst σ.lift τ.lift t₁, Cmp.proof_subst_subst σ.lift τ.lift t₂]
  | _, _, _, σ, τ, _, _, .abort v => by
    simp only [Cmp.subst, Val.proof_subst_subst σ τ v]
  | _, _, _, σ, τ, _, _, .stoup => by
    simp only [Cmp.subst]
  | _, _, _, σ, τ, _, _, .lapp v t => by
    simp only [Cmp.subst, Val.proof_subst_subst σ τ v, Cmp.proof_subst_subst σ τ t]
  | _, _, _, σ, τ, _, _, .slet t u => by
    simp only [Cmp.subst, Cmp.proof_subst_subst σ τ t, Cmp.proof_subst_subst σ τ u]
  | _, _, _, σ, τ, _, _, .star => by
    simp only [Cmp.subst]
  | _, _, _, σ, τ, _, _, .letstar t u => by
    simp only [Cmp.subst, Cmp.proof_subst_subst σ τ t, Cmp.proof_subst_subst σ τ u]
  | _, _, _, σ, τ, _, _, .tens v t => by
    simp only [Cmp.subst, Val.proof_subst_subst σ τ v, Cmp.proof_subst_subst σ τ t]
  | _, _, _, σ, τ, _, _, .lettens t u => by
    simp only [Cmp.subst, Subst.proof_lift_comp, Cmp.proof_subst_subst σ τ t, Cmp.proof_subst_subst σ.lift τ.lift u]
  | _, _, _, σ, τ, _, _, .lam t => by
    simp only [Cmp.subst, Subst.proof_lift_comp, Cmp.proof_subst_subst σ.lift τ.lift t]
  | _, _, _, σ, τ, _, _, .app t v => by
    simp only [Cmp.subst, Cmp.proof_subst_subst σ τ t, Val.proof_subst_subst σ τ v]
  | _, _, _, σ, τ, _, _, .pair t u => by
    simp only [Cmp.subst, Cmp.proof_subst_subst σ τ t, Cmp.proof_subst_subst σ τ u]
  | _, _, _, σ, τ, _, _, .fst t => by
    simp only [Cmp.subst, Cmp.proof_subst_subst σ τ t]
  | _, _, _, σ, τ, _, _, .snd t => by
    simp only [Cmp.subst, Cmp.proof_subst_subst σ τ t]
  | _, _, _, σ, τ, _, _, .top => by
    simp only [Cmp.subst]
  | _, _, _, σ, τ, _, _, .inl t => by
    simp only [Cmp.subst, Cmp.proof_subst_subst σ τ t]
  | _, _, _, σ, τ, _, _, .inr t => by
    simp only [Cmp.subst, Cmp.proof_subst_subst σ τ t]
  | _, _, _, σ, τ, _, _, .match_ t u₁ u₂ => by
    simp only [Cmp.subst, Cmp.proof_subst_subst σ τ t, Cmp.proof_subst_subst σ τ u₁, Cmp.proof_subst_subst σ τ u₂]
  | _, _, _, σ, τ, _, _, .absurd t => by
    simp only [Cmp.subst, Cmp.proof_subst_subst σ τ t]
  | _, _, _, σ, τ, _, _, .opd f v => by
    simp only [Cmp.subst, Val.proof_subst_subst σ τ v]
  | _, _, _, σ, τ, _, _, .opl f v t => by
    simp only [Cmp.subst, Val.proof_subst_subst σ τ v, Cmp.proof_subst_subst σ τ t]
  | _, _, _, σ, τ, _, _, .iter s t => by
    simp only [Cmp.subst, Cmp.proof_subst_subst σ τ s, Cmp.proof_subst_subst σ τ t]
  | _, _, _, σ, τ, _, _, .fix s t => by
    simp only [Cmp.subst, Cmp.proof_subst_subst σ τ s, Cmp.proof_subst_subst σ τ t]
end

theorem Subst.proof_lift_id {Γ : Ctx S} {A : VTy S.Base} :
    (Subst.id Γ).lift (A := A) = Subst.id (A :: Γ) := by
  funext B x; cases x <;> rfl

mutual
theorem Val.proof_subst_id : ∀ {Γ : Ctx S}  {A : VTy S.Base} (v : Val S Γ A),
    v.subst (Subst.id Γ) = v
  | _, _, .var x => rfl
  | _, _, .unit => by
    simp only [Val.subst]
  | _, _, .pair v w => by
    simp only [Val.subst, Val.proof_subst_id v, Val.proof_subst_id w]
  | _, _, .pop p v => by
    simp only [Val.subst, Val.proof_subst_id v]
  | _, _, .inl v => by
    simp only [Val.subst, Val.proof_subst_id v]
  | _, _, .inr v => by
    simp only [Val.subst, Val.proof_subst_id v]
  | _, _, .llam t => by
    simp only [Val.subst, Cmp.proof_subst_id t]
  | _, _, .let_ v w => by
    simp only [Val.subst, Subst.proof_lift_id, Val.proof_subst_id v, Val.proof_subst_id w]
  | _, _, .letpair v w => by
    simp only [Val.subst, Subst.proof_lift_id, Val.proof_subst_id v, Val.proof_subst_id w]
  | _, _, .case v w₁ w₂ => by
    simp only [Val.subst, Subst.proof_lift_id, Val.proof_subst_id v, Val.proof_subst_id w₁, Val.proof_subst_id w₂]
  | _, _, .abort v => by
    simp only [Val.subst, Val.proof_subst_id v]
theorem Cmp.proof_subst_id : ∀ {Γ : Ctx S}  {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ P),
    t.subst (Subst.id Γ) = t
  | _, _, _, .let_ v t => by
    simp only [Cmp.subst, Subst.proof_lift_id, Val.proof_subst_id v, Cmp.proof_subst_id t]
  | _, _, _, .letpair v t => by
    simp only [Cmp.subst, Subst.proof_lift_id, Val.proof_subst_id v, Cmp.proof_subst_id t]
  | _, _, _, .case v t₁ t₂ => by
    simp only [Cmp.subst, Subst.proof_lift_id, Val.proof_subst_id v, Cmp.proof_subst_id t₁, Cmp.proof_subst_id t₂]
  | _, _, _, .abort v => by
    simp only [Cmp.subst, Val.proof_subst_id v]
  | _, _, _, .stoup => by
    simp only [Cmp.subst]
  | _, _, _, .lapp v t => by
    simp only [Cmp.subst, Val.proof_subst_id v, Cmp.proof_subst_id t]
  | _, _, _, .slet t u => by
    simp only [Cmp.subst, Cmp.proof_subst_id t, Cmp.proof_subst_id u]
  | _, _, _, .star => by
    simp only [Cmp.subst]
  | _, _, _, .letstar t u => by
    simp only [Cmp.subst, Cmp.proof_subst_id t, Cmp.proof_subst_id u]
  | _, _, _, .tens v t => by
    simp only [Cmp.subst, Val.proof_subst_id v, Cmp.proof_subst_id t]
  | _, _, _, .lettens t u => by
    simp only [Cmp.subst, Subst.proof_lift_id, Cmp.proof_subst_id t, Cmp.proof_subst_id u]
  | _, _, _, .lam t => by
    simp only [Cmp.subst, Subst.proof_lift_id, Cmp.proof_subst_id t]
  | _, _, _, .app t v => by
    simp only [Cmp.subst, Cmp.proof_subst_id t, Val.proof_subst_id v]
  | _, _, _, .pair t u => by
    simp only [Cmp.subst, Cmp.proof_subst_id t, Cmp.proof_subst_id u]
  | _, _, _, .fst t => by
    simp only [Cmp.subst, Cmp.proof_subst_id t]
  | _, _, _, .snd t => by
    simp only [Cmp.subst, Cmp.proof_subst_id t]
  | _, _, _, .top => by
    simp only [Cmp.subst]
  | _, _, _, .inl t => by
    simp only [Cmp.subst, Cmp.proof_subst_id t]
  | _, _, _, .inr t => by
    simp only [Cmp.subst, Cmp.proof_subst_id t]
  | _, _, _, .match_ t u₁ u₂ => by
    simp only [Cmp.subst, Cmp.proof_subst_id t, Cmp.proof_subst_id u₁, Cmp.proof_subst_id u₂]
  | _, _, _, .absurd t => by
    simp only [Cmp.subst, Cmp.proof_subst_id t]
  | _, _, _, .opd f v => by
    simp only [Cmp.subst, Val.proof_subst_id v]
  | _, _, _, .opl f v t => by
    simp only [Cmp.subst, Val.proof_subst_id v, Cmp.proof_subst_id t]
  | _, _, _, .iter s t => by
    simp only [Cmp.subst, Cmp.proof_subst_id s, Cmp.proof_subst_id t]
  | _, _, _, .fix s t => by
    simp only [Cmp.subst, Cmp.proof_subst_id s, Cmp.proof_subst_id t]
end

theorem Val.proof_ren_eq_subst {Γ Γ' : Ctx S} {C : VTy S.Base} (ρ : Ren Γ Γ') (e : Val S (Γ) C) :
    e.ren ρ = e.subst (Subst.ofRen ρ) :=
  (Val.proof_subst_id _).symm.trans (Val.proof_subst_ren ρ (Subst.id _) e)

theorem Val.proof_subst_wk {Γ : Ctx S} {A : VTy S.Base} {C : VTy S.Base} (e : Val S (Γ) C) :
    e.subst (Subst.wk (A := A)) = e.wk := (Val.proof_ren_eq_subst Ren.wk e).symm

theorem Val.proof_wk_subst_cons {Γ Γ' : Ctx S} {A : VTy S.Base} {C : VTy S.Base} (e : Val S (Γ) C) (σ : Subst Γ Γ')
    (v : Val S Γ' A) : e.wk.subst (σ.cons v) = e.subst σ :=
  Val.proof_subst_ren Ren.wk (σ.cons v) e

theorem Val.proof_wk_subst₁ {Γ : Ctx S} {A : VTy S.Base} {C : VTy S.Base} (e : Val S (Γ) C) (v : Val S Γ A) :
    e.wk.subst₁ v = e :=
  (Val.proof_wk_subst_cons e _ v).trans (Val.proof_subst_id e)

theorem Cmp.proof_wk_ren_lift {Γ Γ' : Ctx S} {A : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (Γ) Δ P) (ρ : Ren Γ Γ') :
    e.wk.ren (ρ.lift (A := A)) = (e.ren ρ).wk :=
  (Cmp.proof_ren_ren Ren.wk ρ.lift e).trans (Cmp.proof_ren_ren ρ Ren.wk e).symm

theorem Cmp.proof_wk_subst_lift {Γ Γ' : Ctx S} {A : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (Γ) Δ P) (σ : Subst Γ Γ') :
    e.wk.subst (σ.lift (A := A)) = (e.subst σ).wk :=
  (Cmp.proof_subst_ren Ren.wk σ.lift e).trans (Cmp.proof_ren_subst σ Ren.wk e).symm

theorem Cmp.proof_wk₂_ren_lift {Γ Γ' : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (Γ) Δ P) (ρ : Ren Γ Γ') :
    (e.ren (Ren.wk.comp Ren.wk)).ren ((ρ.lift (A := A)).lift (A := B)) =
      (e.ren ρ).ren (Ren.wk.comp Ren.wk) :=
  (Cmp.proof_ren_ren (Ren.wk.comp Ren.wk) ρ.lift.lift e).trans
    (Cmp.proof_ren_ren ρ (Ren.wk.comp Ren.wk) e).symm

theorem Subst.proof_wk₂_thenSubst_lift_lift {Γ Γ' : Ctx S} {A B : VTy S.Base} (σ : Subst Γ Γ') :
    (Ren.wk.comp Ren.wk).thenSubst ((σ.lift (A := A)).lift (A := B)) =
      σ.thenRen (Ren.wk.comp Ren.wk) := by
  funext C x; exact Val.proof_ren_ren _ _ (σ x)

theorem Val.proof_wk₁_subst₁_var {Γ : Ctx S} {A : VTy S.Base} {C : VTy S.Base} (e : Val S (A :: Γ) C) :
    e.wk₁.subst₁ (.var .z) = e := by
  show (e.ren _).subst _ = _
  rw [Val.proof_subst_ren]
  refine Eq.trans ?_ (Val.proof_subst_id e)
  congr 1; funext B x; cases x <;> rfl

theorem Cmp.proof_wk₂_subst_lift {Γ Γ' : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (Γ) Δ P) (σ : Subst Γ Γ') :
    (e.ren (Ren.wk.comp Ren.wk)).subst ((σ.lift (A := A)).lift (A := B)) =
      (e.subst σ).ren (Ren.wk.comp Ren.wk) := by
  rw [Cmp.proof_subst_ren, Cmp.proof_ren_subst, Subst.proof_wk₂_thenSubst_lift_lift]

theorem Cmp.proof_wk₁_subst₁_var {Γ : Ctx S} {A : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (A :: Γ) Δ P) :
    e.wk₁.subst₁ (.var .z) = e := by
  show (e.ren _).subst _ = _
  rw [Cmp.proof_subst_ren]
  refine Eq.trans ?_ (Cmp.proof_subst_id e)
  congr 1; funext B x; cases x <;> rfl

@[local simp] theorem Subst.proof_tail_apply {Γ Γ' : Ctx S} {A B : VTy S.Base} (σ : Subst (A :: Γ) Γ')
    (x : Var Γ B) : σ.tail x = σ (.s x) := rfl

theorem Subst.proof_lift_comp_cons {Γ Γ' Γ'' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ')
    (τ : Subst Γ' Γ'') (v : Val S Γ'' A) : σ.lift.comp (τ.cons v) = (σ.comp τ).cons v := by
  funext B x
  cases x with
  | z => rfl
  | s x => exact Val.proof_wk_subst_cons (σ x) τ v

theorem Subst.proof_id_cons_cons_thenRen {Γ Γ' : Ctx S} {A B : VTy S.Base} (v : Val S Γ A)
    (w : Val S Γ B) (ρ : Ren Γ Γ') :
    (((Subst.id Γ).cons v).cons w).thenRen ρ =
      ρ.lift.lift.thenSubst (((Subst.id Γ').cons (v.ren ρ)).cons (w.ren ρ)) := by
  funext C x
  cases x with
  | z => rfl
  | s x => cases x <;> rfl

theorem Subst.proof_wk_cons_comp_lift {Γ Γ' : Ctx S} {A B : VTy S.Base} (h : Val S (B :: Γ) A)
    (σ : Subst Γ Γ') :
    (Subst.wk.cons h).comp σ.lift = σ.lift.comp (Subst.wk.cons (h.subst σ.lift)) := by
  funext C x
  cases x with
  | z => rfl
  | s x =>
    show (σ x).ren Ren.wk = ((σ x).ren Ren.wk).subst (Subst.wk.cons (h.subst σ.lift))
    rw [Val.proof_wk_subst_cons, Val.proof_subst_wk]

theorem Subst.proof_pair_comp_lift_lift {Γ Γ' : Ctx S} {A B : VTy S.Base} (σ : Subst Γ Γ') :
    (Subst.pair (A := A) (B := B)).comp σ.lift.lift = σ.lift.comp Subst.pair := by
  funext C x
  cases x with
  | z => rfl
  | s x =>
    show ((σ x).ren Ren.wk).ren Ren.wk = ((σ x).ren Ren.wk).subst Subst.pair
    rw [Val.proof_ren_ren, Val.proof_ren_eq_subst]
    exact (Val.proof_wk_subst_cons (σ x) _ _).symm

theorem Subst.proof_id_cons_cons_eq {Γ : Ctx S} {A B : VTy S.Base} (v : Val S Γ A) (w : Val S Γ B) :
    ((Subst.id Γ).cons v).cons w =
      ((Subst.id (A :: Γ)).cons w.wk).comp ((Subst.id Γ).cons v) := by
  funext C x
  cases x with
  | z => exact (Val.proof_wk_subst₁ w v).symm
  | s x => rfl

theorem Val.proof_wk₁₁_subst_pair_subst₂ {Γ : Ctx S} {A B : VTy S.Base} {C : VTy S.Base} (e : Val S (B :: A :: Γ) C) :
    ((e.ren Ren.wk.lift.lift).subst (Subst.pair (A := A) (B := B)).lift.lift).subst₂
      (.var (.s .z)) (.var .z) = e := by
  show ((e.ren _).subst _).subst _ = e
  rw [Val.proof_subst_ren, Val.proof_subst_subst]
  refine Eq.trans ?_ (Val.proof_subst_id e)
  congr 1; funext C x
  cases x with
  | z => rfl
  | s x => cases x <;> rfl

theorem Cmp.proof_wk₁₁_subst_pair_subst₂ {Γ : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (B :: A :: Γ) Δ P) :
    ((e.ren Ren.wk.lift.lift).subst (Subst.pair (A := A) (B := B)).lift.lift).subst₂
      (.var (.s .z)) (.var .z) = e := by
  show ((e.ren _).subst _).subst _ = e
  rw [Cmp.proof_subst_ren, Cmp.proof_subst_subst]
  refine Eq.trans ?_ (Cmp.proof_subst_id e)
  congr 1; funext C x
  cases x with
  | z => rfl
  | s x => cases x <;> rfl

@[local simp] theorem Cmp.proof_stoup_ssubst {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ P) :
    Cmp.stoup.ssubst t = t := by
  simp only [Cmp.ssubst]

theorem Cmp.proof_ssubst_ren : ∀ {Γ Γ' : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} (ρ : Ren Γ Γ')
    (u : Cmp S Γ (some P) Q) (t : Cmp S Γ Δ P), (u.ssubst t).ren ρ = (u.ren ρ).ssubst (t.ren ρ)
  | _, _, _, _, _, ρ, .let_ v u, t => by
    simp only [Cmp.ren, Cmp.ssubst, Cmp.proof_wk_ren_lift, Cmp.proof_ssubst_ren ρ.lift u t.wk]
  | _, _, _, _, _, ρ, .letpair v u, t => by
    simp only [Cmp.ren, Cmp.ssubst, Cmp.proof_wk₂_ren_lift, Cmp.proof_ssubst_ren ρ.lift.lift u (t.ren (Ren.wk.comp Ren.wk))]
  | _, _, _, _, _, ρ, .case v u u', t => by
    simp only [Cmp.ren, Cmp.ssubst, Cmp.proof_wk_ren_lift, Cmp.proof_ssubst_ren ρ.lift u t.wk, Cmp.proof_ssubst_ren ρ.lift u' t.wk]
  | _, _, _, _, _, ρ, .abort v, t => by
    simp only [Cmp.ren, Cmp.ssubst]
  | _, _, _, _, _, ρ, .stoup, t => by
    simp only [Cmp.ren, Cmp.ssubst]
  | _, _, _, _, _, ρ, .lapp v u, t => by
    simp only [Cmp.ren, Cmp.ssubst, Cmp.proof_ssubst_ren ρ u t]
  | _, _, _, _, _, ρ, .slet u u', t => by
    simp only [Cmp.ren, Cmp.ssubst, Cmp.proof_ssubst_ren ρ u t]
  | _, _, _, _, _, ρ, .letstar u u', t => by
    simp only [Cmp.ren, Cmp.ssubst, Cmp.proof_ssubst_ren ρ u t]
  | _, _, _, _, _, ρ, .tens v u, t => by
    simp only [Cmp.ren, Cmp.ssubst, Cmp.proof_ssubst_ren ρ u t]
  | _, _, _, _, _, ρ, .lettens u u', t => by
    simp only [Cmp.ren, Cmp.ssubst, Cmp.proof_ssubst_ren ρ u t]
  | _, _, _, _, _, ρ, .lam u, t => by
    simp only [Cmp.ren, Cmp.ssubst, Cmp.proof_wk_ren_lift, Cmp.proof_ssubst_ren ρ.lift u t.wk]
  | _, _, _, _, _, ρ, .app u v, t => by
    simp only [Cmp.ren, Cmp.ssubst, Cmp.proof_ssubst_ren ρ u t]
  | _, _, _, _, _, ρ, .pair u u', t => by
    simp only [Cmp.ren, Cmp.ssubst, Cmp.proof_ssubst_ren ρ u t, Cmp.proof_ssubst_ren ρ u' t]
  | _, _, _, _, _, ρ, .fst u, t => by
    simp only [Cmp.ren, Cmp.ssubst, Cmp.proof_ssubst_ren ρ u t]
  | _, _, _, _, _, ρ, .snd u, t => by
    simp only [Cmp.ren, Cmp.ssubst, Cmp.proof_ssubst_ren ρ u t]
  | _, _, _, _, _, ρ, .top, t => by
    simp only [Cmp.ren, Cmp.ssubst]
  | _, _, _, _, _, ρ, .inl u, t => by
    simp only [Cmp.ren, Cmp.ssubst, Cmp.proof_ssubst_ren ρ u t]
  | _, _, _, _, _, ρ, .inr u, t => by
    simp only [Cmp.ren, Cmp.ssubst, Cmp.proof_ssubst_ren ρ u t]
  | _, _, _, _, _, ρ, .match_ u u₁ u₂, t => by
    simp only [Cmp.ren, Cmp.ssubst, Cmp.proof_ssubst_ren ρ u t]
  | _, _, _, _, _, ρ, .absurd u, t => by
    simp only [Cmp.ren, Cmp.ssubst, Cmp.proof_ssubst_ren ρ u t]
  | _, _, _, _, _, ρ, .opl f v u, t => by
    simp only [Cmp.ren, Cmp.ssubst, Cmp.proof_ssubst_ren ρ u t]
  | _, _, _, _, _, ρ, .iter r b, t => by
    simp only [Cmp.ren, Cmp.ssubst, Cmp.proof_ssubst_ren ρ r t]
  | _, _, _, _, _, ρ, .fix r b, t => by
    simp only [Cmp.ren, Cmp.ssubst, Cmp.proof_ssubst_ren ρ r t]

theorem Cmp.proof_ssubst_subst : ∀ {Γ Γ' : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} (σ : Subst Γ Γ')
    (u : Cmp S Γ (some P) Q) (t : Cmp S Γ Δ P),
    (u.ssubst t).subst σ = (u.subst σ).ssubst (t.subst σ)
  | _, _, _, _, _, σ, .let_ v u, t => by
    simp only [Cmp.subst, Cmp.ssubst, Cmp.proof_wk_subst_lift, Cmp.proof_ssubst_subst σ.lift u t.wk]
  | _, _, _, _, _, σ, .letpair v u, t => by
    simp only [Cmp.subst, Cmp.ssubst, Cmp.proof_wk₂_subst_lift, Cmp.proof_ssubst_subst σ.lift.lift u (t.ren (Ren.wk.comp Ren.wk))]
  | _, _, _, _, _, σ, .case v u u', t => by
    simp only [Cmp.subst, Cmp.ssubst, Cmp.proof_wk_subst_lift, Cmp.proof_ssubst_subst σ.lift u t.wk, Cmp.proof_ssubst_subst σ.lift u' t.wk]
  | _, _, _, _, _, σ, .abort v, t => by
    simp only [Cmp.subst, Cmp.ssubst]
  | _, _, _, _, _, σ, .stoup, t => by
    simp only [Cmp.subst, Cmp.ssubst]
  | _, _, _, _, _, σ, .lapp v u, t => by
    simp only [Cmp.subst, Cmp.ssubst, Cmp.proof_ssubst_subst σ u t]
  | _, _, _, _, _, σ, .slet u u', t => by
    simp only [Cmp.subst, Cmp.ssubst, Cmp.proof_ssubst_subst σ u t]
  | _, _, _, _, _, σ, .letstar u u', t => by
    simp only [Cmp.subst, Cmp.ssubst, Cmp.proof_ssubst_subst σ u t]
  | _, _, _, _, _, σ, .tens v u, t => by
    simp only [Cmp.subst, Cmp.ssubst, Cmp.proof_ssubst_subst σ u t]
  | _, _, _, _, _, σ, .lettens u u', t => by
    simp only [Cmp.subst, Cmp.ssubst, Cmp.proof_ssubst_subst σ u t]
  | _, _, _, _, _, σ, .lam u, t => by
    simp only [Cmp.subst, Cmp.ssubst, Cmp.proof_wk_subst_lift, Cmp.proof_ssubst_subst σ.lift u t.wk]
  | _, _, _, _, _, σ, .app u v, t => by
    simp only [Cmp.subst, Cmp.ssubst, Cmp.proof_ssubst_subst σ u t]
  | _, _, _, _, _, σ, .pair u u', t => by
    simp only [Cmp.subst, Cmp.ssubst, Cmp.proof_ssubst_subst σ u t, Cmp.proof_ssubst_subst σ u' t]
  | _, _, _, _, _, σ, .fst u, t => by
    simp only [Cmp.subst, Cmp.ssubst, Cmp.proof_ssubst_subst σ u t]
  | _, _, _, _, _, σ, .snd u, t => by
    simp only [Cmp.subst, Cmp.ssubst, Cmp.proof_ssubst_subst σ u t]
  | _, _, _, _, _, σ, .top, t => by
    simp only [Cmp.subst, Cmp.ssubst]
  | _, _, _, _, _, σ, .inl u, t => by
    simp only [Cmp.subst, Cmp.ssubst, Cmp.proof_ssubst_subst σ u t]
  | _, _, _, _, _, σ, .inr u, t => by
    simp only [Cmp.subst, Cmp.ssubst, Cmp.proof_ssubst_subst σ u t]
  | _, _, _, _, _, σ, .match_ u u₁ u₂, t => by
    simp only [Cmp.subst, Cmp.ssubst, Cmp.proof_ssubst_subst σ u t]
  | _, _, _, _, _, σ, .absurd u, t => by
    simp only [Cmp.subst, Cmp.ssubst, Cmp.proof_ssubst_subst σ u t]
  | _, _, _, _, _, σ, .opl f v u, t => by
    simp only [Cmp.subst, Cmp.ssubst, Cmp.proof_ssubst_subst σ u t]
  | _, _, _, _, _, σ, .iter r b, t => by
    simp only [Cmp.subst, Cmp.ssubst, Cmp.proof_ssubst_subst σ r t]
  | _, _, _, _, _, σ, .fix r b, t => by
    simp only [Cmp.subst, Cmp.ssubst, Cmp.proof_ssubst_subst σ r t]

theorem Cmp.proof_ssubst_ssubst : ∀ {Γ : Ctx S} {Δ : Stoup S} {P Q R : CTy S.Base}
    (u : Cmp S Γ (some Q) R) (t : Cmp S Γ (some P) Q) (s : Cmp S Γ Δ P),
    (u.ssubst t).ssubst s = u.ssubst (t.ssubst s)
  | _, _, _, _, _, .let_ v u, t, s => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_ren, Cmp.proof_ssubst_ssubst u t.wk s.wk]
  | _, _, _, _, _, .letpair v u, t, s => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_ren, Cmp.proof_ssubst_ssubst u (t.ren (Ren.wk.comp Ren.wk)) (s.ren (Ren.wk.comp Ren.wk))]
  | _, _, _, _, _, .case v u u', t, s => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_ren, Cmp.proof_ssubst_ssubst u t.wk s.wk, Cmp.proof_ssubst_ssubst u' t.wk s.wk]
  | _, _, _, _, _, .abort v, t, s => by
    simp only [Cmp.ssubst]
  | _, _, _, _, _, .stoup, t, s => by
    simp only [Cmp.ssubst]
  | _, _, _, _, _, .lapp v u, t, s => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_ssubst u t s]
  | _, _, _, _, _, .slet u u', t, s => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_ssubst u t s]
  | _, _, _, _, _, .letstar u u', t, s => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_ssubst u t s]
  | _, _, _, _, _, .tens v u, t, s => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_ssubst u t s]
  | _, _, _, _, _, .lettens u u', t, s => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_ssubst u t s]
  | _, _, _, _, _, .lam u, t, s => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_ren, Cmp.proof_ssubst_ssubst u t.wk s.wk]
  | _, _, _, _, _, .app u v, t, s => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_ssubst u t s]
  | _, _, _, _, _, .pair u u', t, s => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_ssubst u t s, Cmp.proof_ssubst_ssubst u' t s]
  | _, _, _, _, _, .fst u, t, s => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_ssubst u t s]
  | _, _, _, _, _, .snd u, t, s => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_ssubst u t s]
  | _, _, _, _, _, .top, t, s => by
    simp only [Cmp.ssubst]
  | _, _, _, _, _, .inl u, t, s => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_ssubst u t s]
  | _, _, _, _, _, .inr u, t, s => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_ssubst u t s]
  | _, _, _, _, _, .match_ u u₁ u₂, t, s => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_ssubst u t s]
  | _, _, _, _, _, .absurd u, t, s => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_ssubst u t s]
  | _, _, _, _, _, .opl f v u, t, s => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_ssubst u t s]
  | _, _, _, _, _, .iter r b, t, s => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_ssubst r t s]
  | _, _, _, _, _, .fix r b, t, s => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_ssubst r t s]

@[local simp] theorem Cmp.proof_ssubst_stoup : ∀ {Γ : Ctx S} {P Q : CTy S.Base} (u : Cmp S Γ (some P) Q),
    u.ssubst .stoup = u
  | _, _, _, .let_ v u => by
    simp only [Cmp.ssubst, Cmp.ren, Cmp.proof_ssubst_stoup u]
  | _, _, _, .letpair v u => by
    simp only [Cmp.ssubst, Cmp.ren, Cmp.proof_ssubst_stoup u]
  | _, _, _, .case v u u' => by
    simp only [Cmp.ssubst, Cmp.ren, Cmp.proof_ssubst_stoup u, Cmp.proof_ssubst_stoup u']
  | _, _, _, .abort v => by
    simp only [Cmp.ssubst]
  | _, _, _, .stoup => by
    simp only [Cmp.ssubst]
  | _, _, _, .lapp v u => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_stoup u]
  | _, _, _, .slet u u' => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_stoup u]
  | _, _, _, .letstar u u' => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_stoup u]
  | _, _, _, .tens v u => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_stoup u]
  | _, _, _, .lettens u u' => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_stoup u]
  | _, _, _, .lam u => by
    simp only [Cmp.ssubst, Cmp.ren, Cmp.proof_ssubst_stoup u]
  | _, _, _, .app u v => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_stoup u]
  | _, _, _, .pair u u' => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_stoup u, Cmp.proof_ssubst_stoup u']
  | _, _, _, .fst u => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_stoup u]
  | _, _, _, .snd u => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_stoup u]
  | _, _, _, .top => by
    simp only [Cmp.ssubst]
  | _, _, _, .inl u => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_stoup u]
  | _, _, _, .inr u => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_stoup u]
  | _, _, _, .match_ u u₁ u₂ => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_stoup u]
  | _, _, _, .absurd u => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_stoup u]
  | _, _, _, .opl f v u => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_stoup u]
  | _, _, _, .iter r b => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_stoup r]
  | _, _, _, .fix r b => by
    simp only [Cmp.ssubst, Cmp.proof_ssubst_stoup r]

end EEC

end SSA
