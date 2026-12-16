module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaSimAt.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaSimAt.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- Two substitutions equal where `φ` holds have lifts equal where `φ` holds of the rest. -/
private theorem lift_eq {Γ Δ : Ctx S} {A : S.Ty} {φ : I.env Δ → Prop} {σ σ' : Subst Γ Δ}
    (hσ : ∀ δ, φ δ → I.substEnv σ δ = I.substEnv σ' δ) (δ : I.env (A :: Δ)) (hδ : φ δ.1) :
    I.substEnv (σ.lift (A := A)) δ = I.substEnv (σ'.lift (A := A)) δ := by
  rw [ModelD16.substEnv_lift', ModelD16.substEnv_lift', hσ δ.1 hδ]

namespace CTm9BA.SimAt

theorem proof_mono {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {P : S.CTy}
    {r : CTm9BA T Γ ξ l P} {r' : CTm9BA T Γ ξ' l P}
    (h : SimAt φ r r') : ∀ {ψ : I.env Γ → Prop}, (∀ γ, ψ γ → φ γ) → SimAt ψ r r' := by
  induction h with
  | stoup => intro ψ _; exact .stoup
  | fst _ ih => intro ψ hψ; exact .fst (ih hψ)
  | snd _ ih => intro ψ hψ; exact .snd (ih hψ)
  | pair _ _ ih ih' => intro ψ hψ; exact .pair (ih hψ) (ih' hψ)
  | top => intro ψ _; exact .top
  | lam _ ih => intro ψ hψ; exact .lam (ih fun γ => hψ γ.1)
  | fix _ _ ih ih' => intro ψ hψ; exact .fix (ih hψ) (ih' hψ)
  | app _ hv ih => intro ψ hψ; exact .app (ih hψ) fun γ hγ => hv γ (hψ γ hγ)
  | let_ hv _ ih => intro ψ hψ; exact .let_ (fun γ hγ => hv γ (hψ γ hγ)) (ih fun γ => hψ γ.1)
  | op f hv _ ih => intro ψ hψ; exact .op f (fun γ hγ => hv γ (hψ γ hγ)) (ih fun γ => hψ γ.1)
  | letpair hv _ ih =>
    intro ψ hψ; exact .letpair (fun γ hγ => hv γ (hψ γ hγ)) (ih fun γ => hψ γ.1.1)
  | case hv _ _ ih ih' =>
    intro ψ hψ
    exact .case (fun γ hγ => hv γ (hψ γ hγ)) (ih fun γ => hψ γ.1) (ih' fun γ => hψ γ.1)
  | abort => intro ψ _; exact .abort
  | slet _ _ ih ih' => intro ψ hψ; exact .slet (ih hψ) (ih' hψ)
  | observe A Q' hQ _ ih =>
    intro ψ hψ; exact .observe A Q' (fun γ hγ => hQ γ (hψ γ.1 hγ)) (ih fun γ => hψ γ.1)
  | fork P' Q' hP hPl hQ hQl _ _ ih ih' =>
    intro ψ hψ
    exact .fork P' Q' (fun γ hγ => hP γ (hψ γ hγ)) hPl (fun γ hγ => hQ γ (hψ γ hγ)) hQl (ih hψ)
      (ih' fun γ => hψ γ.1)
  | join hv _ ih => intro ψ hψ; exact .join (fun γ hγ => hv γ (hψ γ hγ)) (ih hψ)
  | detach hv _ ih => intro ψ hψ; exact .detach (fun γ hγ => hv γ (hψ γ hγ)) (ih hψ)
  | newlock R' hR hRl _ ih =>
    intro ψ hψ; exact .newlock R' (fun γ hγ => hR γ (hψ γ hγ)) hRl (ih fun γ => hψ γ.1)
  | acquire hv _ ih => intro ψ hψ; exact .acquire (fun γ hγ => hv γ (hψ γ hγ)) (ih hψ)
  | release hv _ ih => intro ψ hψ; exact .release (fun γ hγ => hv γ (hψ γ hγ)) (ih hψ)
  | destroy hv _ ih => intro ψ hψ; exact .destroy (fun γ hγ => hv γ (hψ γ hγ)) (ih hψ)

/-- The property of the environment, under a lifted substitution. -/
private theorem lift_of {Γ Δ : Ctx S} {A : S.Ty} {φ : I.env Γ → Prop} {ψ : I.env Δ → Prop}
    {σ : Subst Γ Δ} (hψ : ∀ δ, ψ δ → φ (I.substEnv σ δ)) (δ : I.env (A :: Δ)) (hδ : ψ δ.1) :
    φ (I.substEnv (σ.lift (A := A)) δ).1 := by
  rw [ModelD16.substEnv_lift']
  exact hψ δ.1 hδ

theorem proof_subst {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {P : S.CTy}
    {r : CTm9BA T Γ ξ l P} {r' : CTm9BA T Γ ξ' l P}
    (h : SimAt φ r r') : ∀ {Δ : Ctx S} {ζ ζ' : Comp Δ} (σ : MSubst ξ ζ) (σ' : MSubst ξ' ζ')
      {ψ : I.env Δ → Prop}, (∀ δ, ψ δ → I.substEnv σ.all δ = I.substEnv σ'.all δ) →
      (∀ δ, ψ δ → φ (I.substEnv σ.all δ)) → SimAt ψ (r.subst σ) (r'.subst σ') := by
  induction h with
  | stoup => intro Δ ζ ζ' σ σ' ψ _ _; exact .stoup
  | fst _ ih => intro Δ ζ ζ' σ σ' ψ hσ hψ; exact .fst (ih σ σ' hσ hψ)
  | snd _ ih => intro Δ ζ ζ' σ σ' ψ hσ hψ; exact .snd (ih σ σ' hσ hψ)
  | pair _ _ ih ih' => intro Δ ζ ζ' σ σ' ψ hσ hψ; exact .pair (ih σ σ' hσ hψ) (ih' σ σ' hσ hψ)
  | top => intro Δ ζ ζ' σ σ' ψ _ _; exact .top
  | lam _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ; exact .lam (ih σ.liftC σ'.liftC (lift_eq hσ) (lift_of hψ))
  | fix _ _ ih ih' => intro Δ ζ ζ' σ σ' ψ hσ hψ; exact .fix (ih σ σ' hσ hψ) (ih' σ σ' hσ hψ)
  | app _ hv ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .app (ih σ σ' hσ hψ) fun δ hδ => by
      rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, ← hσ δ hδ, hv _ (hψ δ hδ)]
  | let_ hv _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .let_ (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, ← hσ δ hδ,
        hv _ (hψ δ hδ)])
      (ih σ.liftC σ'.liftC (lift_eq hσ) (lift_of hψ))
  | op f hv _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .op f (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, ← hσ δ hδ,
        hv _ (hψ δ hδ)])
      (ih σ.liftC σ'.liftC (lift_eq hσ) (lift_of hψ))
  | letpair hv _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .letpair (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, ← hσ δ
        hδ, hv _ (hψ δ hδ)])
      (ih σ.liftC.liftC σ'.liftC.liftC (fun δ hδ => lift_eq (lift_eq hσ) δ hδ) fun δ hδ => by
        rw [MSubst.liftC_all, ModelD16.substEnv_lift']
        exact lift_of hψ δ.1 hδ)
  | case hv _ _ ih ih' =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .case (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, ← hσ δ hδ,
        hv _ (hψ δ hδ)])
      (ih σ.liftC σ'.liftC (lift_eq hσ) (lift_of hψ))
      (ih' σ.liftC σ'.liftC (lift_eq hσ) (lift_of hψ))
  | abort => intro Δ ζ ζ' σ σ' ψ _ _; exact .abort
  | slet _ _ ih ih' => intro Δ ζ ζ' σ σ' ψ hσ hψ; exact .slet (ih σ σ' hσ hψ) (ih' σ σ' hσ hψ)
  | observe A Q' hQ _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .observe A _ (fun δ hδ => (hQ _ (lift_of hψ δ hδ)).trans
      (congrArg (AssnD16.sat _) (lift_eq hσ δ hδ))) (ih σ.liftG σ'.liftG (lift_eq hσ) (lift_of hψ))
  | fork P' Q' hP hPl hQ hQl _ _ ih ih' =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .fork _ _ (fun δ hδ => by rw [FmlInD16.subst_at, FmlInD16.subst_at, ← hσ δ hδ, hP _ (hψ δ hδ)])
        hPl
      (fun δ hδ => by rw [FmlInD16.subst_at, FmlInD16.subst_at, ← hσ δ hδ, hQ _ (hψ δ hδ)]) hQl
      (ih σ σ' hσ hψ)
      (ih' σ.liftC σ'.liftC (lift_eq hσ) (lift_of hψ))
  | join hv _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .join (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, ← hσ δ hδ,
        hv _ (hψ δ hδ)]) (ih σ σ' hσ hψ)
  | detach hv _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .detach (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, ← hσ δ hδ,
        hv _ (hψ δ hδ)]) (ih σ σ' hσ hψ)
  | newlock R' hR hRl _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .newlock _ (fun δ hδ => by rw [FmlInD16.subst_at, FmlInD16.subst_at, ← hσ δ hδ, hR _ (hψ δ hδ)])
        hRl
      (ih σ.liftC σ'.liftC (lift_eq hσ) (lift_of hψ))
  | acquire hv _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .acquire (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, ← hσ δ
        hδ, hv _ (hψ δ hδ)]) (ih σ σ' hσ hψ)
  | release hv _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .release (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, ← hσ δ
        hδ, hv _ (hψ δ hδ)]) (ih σ σ' hσ hψ)
  | destroy hv _ ih =>
    intro Δ ζ ζ' σ σ' ψ hσ hψ
    exact .destroy (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, ← hσ δ
        hδ, hv _ (hψ δ hδ)]) (ih σ σ' hσ hψ)

theorem proof_wk {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {P : S.CTy}
    {r : CTm9BA T Γ ξ l P} {r' : CTm9BA T Γ ξ' l P} (h : SimAt φ r r') (A : S.Ty) :
    SimAt (fun γ : I.env (A :: Γ) => φ γ.1) (r.wk (A := A)) r'.wk := by
  rw [CTm9BA.wk_eq_subst, CTm9BA.wk_eq_subst]
  refine h.proof_subst MSubst.wkC9BA MSubst.wkC9BA (fun _ _ => rfl) fun δ hδ => ?_
  obtain ⟨δ, a⟩ := δ
  rw [I.substEnv_wk]
  exact hδ

theorem proof_wkG {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {P : S.CTy}
    {r : CTm9BA T Γ ξ l P} {r' : CTm9BA T Γ ξ' l P} (h : SimAt φ r r') (A : S.Ty) :
    SimAt (fun γ : I.env (A :: Γ) => φ γ.1) (r.wkG (A := A)) r'.wkG := by
  rw [CTm9BA.wkG_eq_subst, CTm9BA.wkG_eq_subst]
  refine h.proof_subst MSubst.wkG9BA MSubst.wkG9BA (fun _ _ => rfl) fun δ hδ => ?_
  obtain ⟨δ, a⟩ := δ
  rw [MSubst.wkG_all, I.substEnv_wk]
  exact hδ

end CTm9BA.SimAt

theorem CTm9BA.proof_simAt_subst : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} →
    (r : CTm9BA T Γ ξ l P) →
    ∀ {Δ : Ctx S} {ζ ζ' : Comp Δ} {σ : MSubst ξ ζ} {σ' : MSubst ξ ζ'} {φ : I.env Δ → Prop},
      (∀ δ, φ δ → I.substEnv σ.all δ = I.substEnv σ'.all δ) →
      CTm9BA.SimAt φ (r.subst σ) (r.subst σ')
  | _, _, _, _, .stoup, _, _, _, _, _, _, _ => .stoup
  | _, _, _, _, .fst t, _, _, _, _, _, _, hσ => .fst (proof_simAt_subst t hσ)
  | _, _, _, _, .snd t, _, _, _, _, _, _, hσ => .snd (proof_simAt_subst t hσ)
  | _, _, _, _, .pair t s, _, _, _, _, _, _, hσ => .pair (proof_simAt_subst t hσ) (proof_simAt_subst s hσ)
  | _, _, _, _, .top, _, _, _, _, _, _, _ => .top
  | _, _, _, _, .lam r, _, _, _, _, _, _, hσ => .lam (proof_simAt_subst r (lift_eq hσ))
  | _, _, _, _, .fix s t, _, _, _, _, _, _, hσ => .fix (proof_simAt_subst s hσ) (proof_simAt_subst t hσ)
  | _, _, _, _, .app t _, _, _, _, _, _, _, hσ =>
      .app (proof_simAt_subst t hσ) fun δ hδ => by
        rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ δ hδ]
  | _, _, _, _, .let_ _ r, _, _, _, _, _, _, hσ =>
      .let_ (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ δ hδ])
        (proof_simAt_subst r (lift_eq hσ))
  | _, _, _, _, .op f _ r, _, _, _, _, _, _, hσ =>
      .op f (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ δ hδ])
        (proof_simAt_subst r (lift_eq hσ))
  | _, _, _, _, .letpair _ r, _, _, _, _, _, _, hσ =>
      .letpair (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ δ hδ])
        (proof_simAt_subst r fun δ hδ => lift_eq (lift_eq hσ) δ hδ)
  | _, _, _, _, .case _ r₁ r₂, _, _, _, _, _, _, hσ =>
      .case (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ δ hδ])
        (proof_simAt_subst r₁ (lift_eq hσ)) (proof_simAt_subst r₂ (lift_eq hσ))
  | _, _, _, _, .abort _, _, _, _, _, _, _, _ => .abort
  | _, _, _, _, .slet t u, _, _, _, _, _, _, hσ => .slet (proof_simAt_subst t hσ) (proof_simAt_subst u hσ)
  | _, _, _, _, .observe A Q r, _, _, _, _, _, _, hσ =>
      .observe A _ (fun δ hδ => by
        show Q.sat (I.substEnv _ δ) = Q.sat (I.substEnv _ δ)
        rw [lift_eq hσ δ hδ]) (proof_simAt_subst r (lift_eq hσ))
  | _, _, _, _, .fork _ _ c r, _, _, _, _, _, _, hσ =>
      .fork _ _ (fun δ hδ => by rw [FmlInD16.subst_at, FmlInD16.subst_at, hσ δ hδ]) rfl
        (fun δ hδ => by rw [FmlInD16.subst_at, FmlInD16.subst_at, hσ δ hδ]) rfl
        (proof_simAt_subst c hσ) (proof_simAt_subst r (lift_eq hσ))
  | _, _, _, _, .join _ r, _, _, _, _, _, _, hσ =>
      .join (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ δ hδ])
          (proof_simAt_subst r hσ)
  | _, _, _, _, .detach _ r, _, _, _, _, _, _, hσ =>
      .detach (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ δ hδ])
          (proof_simAt_subst r hσ)
  | _, _, _, _, .newlock _ r, _, _, _, _, _, _, hσ =>
      .newlock _ (fun δ hδ => by rw [FmlInD16.subst_at, FmlInD16.subst_at, hσ δ hδ]) rfl
        (proof_simAt_subst r (lift_eq hσ))
  | _, _, _, _, .acquire _ r, _, _, _, _, _, _, hσ =>
      .acquire (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ δ hδ])
          (proof_simAt_subst r hσ)
  | _, _, _, _, .release _ r, _, _, _, _, _, _, hσ =>
      .release (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ δ hδ])
          (proof_simAt_subst r hσ)
  | _, _, _, _, .destroy _ r, _, _, _, _, _, _, hσ =>
      .destroy (fun δ hδ => by rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst, hσ δ hδ])
          (proof_simAt_subst r hσ)

variable {𝓔 : CEffAlg9BA T}

variable {Sg : SpecsD16 I} {Ax : CAx9BA T}

theorem CDerOn9BA.proof_simAtOK {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hn : R false .narrowReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {j : CJudg9BA T 𝓔}
    (h : CDerOn9BA Sg 𝓔 Ax R j) : j.SimAtOK Sg Ax R := by
  induction h with
  | stoup hc μ => intro F ξ' t' h; cases h; exact .stoup hc μ
  | fst hc μ _ ih => intro F ξ' t' h; cases h with | fst h => exact .fst hc μ (ih F _ _ h)
  | snd hc μ _ ih => intro F ξ' t' h; cases h with | snd h => exact .snd hc μ (ih F _ _ h)
  | pair hc μ _ _ ih ih' =>
    intro F ξ' t' h; cases h with | pair h h' => exact .pair hc μ (ih F _ _ h) (ih' F _ _ h')
  | top hc μ => intro F ξ' t' h; cases h; exact .top hc μ
  | lam hc μ _ ih =>
    intro F ξ' t' h
    cases h with
    | lam h =>
      have h₁ := ih F.wk _ _ h
      rw [← LTyRD16.wk_star] at h₁
      exact .lam hc μ h₁
  | fix hc _ _ ih ih' =>
    intro F ξ' t' h; cases h with | fix h h' => exact .fix hc (ih F _ _ h) (ih' F _ _ h')
  | fixTotal hc ρ hρ hwf _ _ ih ih' =>
    intro F ξ' t' h
    cases h with
    | fix h h' =>
      have h₁ := ih' F.wk _ _ (h'.proof_wkG _)
      simp only [LTyRD16.star_prod, ← LTyRD16.wk_star, LTyRD16.lower_star_wk] at h₁
      rw [LTyRD16.ex_star]
      exact .fixTotal hc ρ hρ hwf (ih F _ _ h) h₁
  | forgetLab hc _ ih => intro F ξ' t' h; exact .forgetLab hc (ih F _ _ h)
  | sletLab hc μ _ _ ih ih' =>
    intro F ξ' t' h; cases h with | slet h h' => exact .sletLab hc μ (ih F _ _ h) (ih' F _ _ h')
  | subLab hc μ _ hM ih => intro F ξ' t' h; exact .subLab hc μ (ih F _ _ h) (hM.star F)
  | narrowLab hc μ _ hL ih => intro F ξ' t' h; exact .narrowLab hc μ (ih F _ _ h) (hL.star F)
  | meet hc μ _ _ ih ih' =>
    intro F ξ' t' h
    rw [LTyRD16.meet_star]
    exact .meet hc μ (ih F _ _ h) (ih' F _ _ h)
  | frameLab _ μ _ F₀ ih =>
    intro F ξ' t' h
    rw [LTyRD16.star_assoc, LTyRD16.star_assoc]
    exact ih (F₀.star F) _ _ (h.proof_mono fun _ hne => CAssnD16.nonempty_right hne)
  | exLab hc μ _ ih =>
    intro F ξ' t' h
    have h₁ := ih F.wk _ _ (h.proof_wkG _)
    rw [← LTyRD16.wk_star] at h₁
    rw [LTyRD16.ex_star]
    exact .exLab hc μ h₁
  | app hc μ _ v hφ ih =>
    intro F ξ' r' h
    cases h with
    | app h hv =>
      rw [CAssnD16.star_congr F (CAssnD16.eqOn_subst _ hv)]
      exact .app hc μ (ih F _ _ h) _ hφ
  | let_ hc μ _ ih =>
    intro F ξ' r' h
    cases h with
    | let_ hv h =>
      have h₁ := ih F.wk _ _ h
      rw [CAssnD16.star_congr F.wk ((CAssnD16.EqOn.refl _ _).and (CAssnD16.eqOn_eqTop hv)),
        ← LTyRD16.wk_star, ← AssnD16.pure_wk_eq (AssnD16.isPure_eqTop _)] at h₁
      exact .let_ hc μ h₁
  | letpair hc μ _ ih =>
    intro F ξ' r' h
    cases h with
    | letpair hv h =>
      have h₁ := ih F.wk.wk _ _ h
      rw [CAssnD16.star_congr F.wk.wk ((CAssnD16.EqOn.refl _ _).and (CAssnD16.eqOn_pairTop hv)),
        ← LTyRD16.wk_star, ← LTyRD16.wk_star, ← AssnD16.pure_wk₂_eq (AssnD16.isPure_pairTop _)] at h₁
      exact .letpair hc μ h₁
  | case hc μ _ _ ih ih' =>
    intro F ξ' r' h
    cases h with
    | case hv h h' =>
      have h₁ := ih F.wk _ _ h
      have h₂ := ih' F.wk _ _ h'
      rw [CAssnD16.star_congr F.wk ((CAssnD16.EqOn.refl _ _).and (CAssnD16.eqOn_inlTop hv)),
        ← LTyRD16.wk_star, ← AssnD16.pure_wk_eq (AssnD16.isPure_inlTop _)] at h₁
      rw [CAssnD16.star_congr F.wk ((CAssnD16.EqOn.refl _ _).and (CAssnD16.eqOn_inrTop hv)),
        ← LTyRD16.wk_star, ← AssnD16.pure_wk_eq (AssnD16.isPure_inrTop _)] at h₂
      exact .case hc μ h₁ h₂
  | abort hc μ v => intro F ξ' r' h; cases h; exact .abort hc μ _
  | sletReg hc μ _ _ ih ih' =>
    intro F ξ' r' h; cases h with | slet h h' => exact .sletReg hc μ (ih F _ _ h) (ih' F _ _ h')
  | conseq hc μ _ hP ih =>
    intro F ξ' r' h; exact .conseq hc μ (ih F _ _ h) (AssnD16.star_mono_left hP F)
  | narrowReg hc μ _ hL ih => intro F ξ' r' h; exact .narrowReg hc μ (ih F _ _ h) (hL.star F)
  | or hc μ _ _ ih ih' =>
    intro F ξ' r' h
    rw [AssnD16.or_star_eq]
    exact .or hc μ (ih F _ _ h) (ih' F _ _ h)
  | bot hc μ =>
    intro F ξ' r' h
    rw [AssnD16.bot_star_eq]
    exact .bot hc μ
  | frameReg _ μ _ F₀ ih =>
    intro F ξ' r' h
    rw [LTyRD16.star_assoc, Std.star_assocD16 _ F₀ F]
    exact ih (F₀.star F) _ _ (h.proof_mono fun _ hne => CAssnD16.nonempty_right hne)
  | exReg hc μ _ ih =>
    intro F ξ' r' h
    have h₁ := ih F.wk _ _ (h.proof_wkG _)
    rw [← LTyRD16.wk_star] at h₁
    rw [Std.ex_starD16]
    exact .exReg hc μ h₁
  | forgetReg hc _ ih => intro F ξ' r' h; exact .forgetReg hc (ih F _ _ h)
  | @op hc μ _ _ _ _ _ v e F₀ _ _ _ ih =>
    intro F ξ' r' h
    cases h with
    | op _ hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssnD16.nonempty_right hne)
      have h₁ := ih F.wk _ _ h
      rw [← LTyRD16.wk_star, ← AssnD16.star_assoc_wk_eq,
        CAssnD16.star_congr (F₀.star F).wk (CAssnD16.eqOn_postAt _ e hv₀)] at h₁
      rw [Std.star_assocD16 _ F₀ F, CAssnD16.star_congr (F₀.star F) (CAssnD16.eqOn_preAt _ e hv₀)]
      exact .subEffectReg hs μ (.op hc μ _ e h₁)
        (𝓔.seq_mono (𝓔.act_congr _ _ _ _ fun γ hne => (hv₀ γ (CAssnD16.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @opFresh hc μ _ _ _ _ _ v e F₀ _ _ hf _ ih =>
    intro F ξ' r' h
    cases h with
    | op _ hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssnD16.nonempty_right hne)
      have h₁ := ih F.wk _ _ h
      rw [← LTyRD16.wk_star, ← AssnD16.pure_assoc_wk_eq AssnD16.isPure_fresh,
        CAssnD16.star_congr (F₀.star F).wk (CAssnD16.eqOn_postAt _ e hv₀)] at h₁
      rw [Std.star_assocD16 _ F₀ F, CAssnD16.star_congr (F₀.star F) (CAssnD16.eqOn_preAt _ e hv₀)]
      exact .subEffectReg hs μ (.opFresh hc μ _ e hf h₁)
        (𝓔.seq_mono (𝓔.act_congr _ _ _ _ fun γ hne => (hv₀ γ (CAssnD16.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @observe hc μ _ _ _ _ _ _ F₀ _ _ e hf _ ih =>
    intro F ξ' r' h
    cases h with
    | observe _ Q' hQ h =>
      have hQ₀ := fun (γ : I.env (_ :: _)) (hne : ((F₀.star F).sat γ.1).Nonempty) =>
        hQ γ (CAssnD16.nonempty_right hne)
      have h₁ := ih F.wk _ _ h
      have e₁ := CAssnD16.star_congr (T := T) (F₀.star F) (CAssnD16.eqOn_liftA_subst e hQ₀)
      rw [← LTyRD16.wk_star, ← AssnD16.pure_assoc_wk'_eq (AssnD16.isPure_eqTop _), e₁] at h₁
      rw [Std.star_assocD16 _ F₀ F, e₁]
      refine .observe hc μ e (fun γ hne => ?_) h₁
      rw [← AssnD16.fam_congr fun a => hQ₀ (γ, a) (CAssnD16.nonempty_right hne)]
      rw [← e₁] at hne
      exact hf γ (AssnD16.nonempty_of_star_frame hne)
  | @fork hc _ _ _ _ P₀ Q₀ F₀ _ φx _ _ εc _ hΦ hent hP _ _ ihc ih =>
    intro F ξ' r' h
    cases h with
    | @fork _ _ _ _ _ _ _ P' Q' _ c' _ _ hPa hPl hQa hQl hcs hrs =>
      have hPa₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hPa γ (CAssnD16.nonempty_right hne)
      have hQa₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hQa γ (CAssnD16.nonempty_right hne)
      have e₁ := CAssnD16.star_congr (F₀.star F) (CAssnD16.eqOn_assn hPa₀)
      -- the child, beside the pure facts of the precondition
      have hc₁ := ihc (AssnD16.emp.and (P₀.assn.star (F₀.star F)).ceil) _ _
        (hcs.proof_mono fun _ ⟨_, _, hne⟩ => CAssnD16.nonempty_right (CAssnD16.nonempty_right hne))
      rw [CAssnD16.fork_child_pre hΦ (hΦ.of_star_frame hent) hPa₀] at hc₁
      have hc₂ : CDerOn9BA Sg 𝓔 Ax R
          (.reg .part (.arr .unit ((obsAnyD16 T (.unit :: _)).star Q'.wk.assn) φx) c'
            (((obsAD16 T _ Q₀.lv ∅).star P'.assn).and (P'.assn.star (F₀.star F)).ceil) εc) :=
        .narrowReg hn .part hc₁
          (SubDD16.arr (CAssnD16.fork_child_post fun γ hne => hQa₀ γ (CAssnD16.nonempty_right hne))
            (Fx.le_refl _))
      rw [hQl] at hc₂
      -- the parent
      have h₁ := ih F.wk _ _ hrs
      rw [← LTyRD16.wk_star, ← AssnD16.star_assoc_wk_eq, CAssnD16.star_congr (F₀.star F).wk
        (CAssnD16.eqOn_handle (Q := Q₀.wk) (Q' := Q'.wk) (fun _ _ => rfl)
          fun γ hne => hQa₀ γ.1 hne)] at h₁
      rw [Std.star_assocD16 _ F₀ F, e₁]
      refine .fork hc (AssnD16.isPure_ceil _) (AssnD16.entails_ceil _) (fun γ hne => ?_) hc₂ h₁
      rw [← hPa₀ γ (CAssnD16.nonempty_right hne)]
      rw [← e₁] at hne
      exact hP γ (AssnD16.nonempty_of_star_frame hne)
  | @forkTotal hc _ _ _ _ P₀ Q₀ F₀ _ φx _ _ εc _ hΦ hent hP hH _ _ ihc ih =>
    intro F ξ' r' h
    cases h with
    | @fork _ _ _ _ _ _ _ P' Q' _ c' _ _ hPa hPl hQa hQl hcs hrs =>
      have hPa₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hPa γ (CAssnD16.nonempty_right hne)
      have hQa₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hQa γ (CAssnD16.nonempty_right hne)
      have e₁ := CAssnD16.star_congr (F₀.star F) (CAssnD16.eqOn_assn hPa₀)
      have hc₁ := ihc (AssnD16.emp.and (P₀.assn.star (F₀.star F)).ceil) _ _
        (hcs.proof_mono fun _ ⟨_, _, hne⟩ => CAssnD16.nonempty_right (CAssnD16.nonempty_right hne))
      rw [CAssnD16.fork_child_pre hΦ (hΦ.of_star_frame hent) hPa₀] at hc₁
      have hc₂ : CDerOn9BA Sg 𝓔 Ax R
          (.reg .tot (.arr .unit ((obsAD16 T (.unit :: _) Q₀.lv ∅).star Q'.wk.assn) φx) c'
            (((obsAD16 T _ Q₀.lv ∅).star P'.assn).and (P'.assn.star (F₀.star F)).ceil) εc) :=
        .narrowReg hn .tot hc₁
          (SubDD16.arr (CAssnD16.fork_child_post fun γ hne => hQa₀ γ (CAssnD16.nonempty_right hne))
            (Fx.le_refl _))
      rw [hQl] at hc₂
      have h₁ := ih F.wk _ _ hrs
      rw [← LTyRD16.wk_star, ← AssnD16.star_assoc_wk_eq, CAssnD16.star_congr (F₀.star F).wk
        (CAssnD16.eqOn_handle (Q := Q₀.wk) (Q' := Q'.wk) (fun _ _ => rfl)
          fun γ hne => hQa₀ γ.1 hne)] at h₁
      rw [Std.star_assocD16 _ F₀ F, e₁]
      refine .forkTotal hc (AssnD16.isPure_ceil _) (AssnD16.entails_ceil _) (fun γ hne => ?_)
        (fun γ hne => ?_) hc₂ h₁
      · rw [← hPa₀ γ (CAssnD16.nonempty_right hne)]
        rw [← e₁] at hne
        exact hP γ (AssnD16.nonempty_of_star_frame hne)
      · rw [← hPa₀ γ (CAssnD16.nonempty_right hne)]
        rw [← e₁] at hne
        exact hH γ (AssnD16.nonempty_of_star_frame hne)
  | @join hc _ _ _ _ _ F₀ _ _ _ _ ih =>
    intro F ξ' r' h
    cases h with
    | join hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssnD16.nonempty_right hne)
      have h₁ := ih F _ _ h
      rw [Std.star_assocD16 _ F₀ F] at h₁ ⊢
      rw [CAssnD16.star_congr (F₀.star F) (CAssnD16.eqOn_handle hv₀ fun _ _ => rfl)]
      exact .subEffectReg hs .part (.join hc h₁)
        (𝓔.seq_mono (𝓔.joinT_congr _ _ _ fun γ hne => (hv₀ γ (CAssnD16.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @joinTotal hc _ _ _ _ _ F₀ _ _ _ _ _ hb _ ih =>
    intro F ξ' r' h
    cases h with
    | join hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssnD16.nonempty_right hne)
      have h₁ := ih F _ _ h
      rw [Std.star_assocD16 _ F₀ F] at h₁ ⊢
      rw [CAssnD16.star_congr (F₀.star F)
        ((CAssnD16.EqOn.refl _ _).star (CAssnD16.eqOn_handle hv₀ fun _ _ => rfl))]
      exact .subEffectReg hs .tot (.joinTotal hc hb h₁)
        (𝓔.seq_mono (𝓔.joinT_congr _ _ _ fun γ hne => (hv₀ γ (CAssnD16.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @detach hc μ _ _ _ _ _ F₀ _ _ _ he _ ih =>
    intro F ξ' r' h
    cases h with
    | detach hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssnD16.nonempty_right hne)
      rw [Std.star_assocD16 _ F₀ F,
        CAssnD16.star_congr (F₀.star F) (CAssnD16.eqOn_handle hv₀ fun _ _ => rfl)]
      exact .subEffectReg hs μ (.detach hc μ he (ih F _ _ h))
        (𝓔.seq_mono (𝓔.detach_congr _ _ _ fun γ hne => (hv₀ γ (CAssnD16.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @newlock hc μ _ _ _ _ R₀ F₀ _ _ hR' hH _ ih =>
    intro F ξ' r' h
    cases h with
    | newlock R' hR hRl h =>
      have hR₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hR γ (CAssnD16.nonempty_right hne)
      have h₁ := ih F.wk _ _ h
      rw [← LTyRD16.wk_star, ← AssnD16.star_assoc_wk_eq, CAssnD16.star_congr (F₀.star F).wk
        (CAssnD16.eqOn_cellA 1 one_pos (le_refl 1) false (R := R₀.wk) (R' := R'.wk)
          (fun _ _ => rfl) fun γ hne => hR₀ γ.1 hne)] at h₁
      have e₁ := CAssnD16.star_congr (F₀.star F) (CAssnD16.eqOn_assn hR₀)
      rw [Std.star_assocD16 _ F₀ F, e₁]
      refine .newlock hc μ (fun γ hne => ?_) (fun hμ γ hne => ?_) h₁
      · rw [← hR₀ γ (CAssnD16.nonempty_right hne)]
        rw [← e₁] at hne
        exact hR' γ (AssnD16.nonempty_of_star_frame hne)
      · rw [← hR₀ γ (CAssnD16.nonempty_right hne)]
        rw [← e₁] at hne
        exact hH hμ γ (AssnD16.nonempty_of_star_frame hne)
  | @acquire hc μ _ _ _ _ _ F₀ _ _ _ _ _ _ _ _ hb _ ih =>
    intro F ξ' r' h
    cases h with
    | acquire hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssnD16.nonempty_right hne)
      have h₁ := ih F _ _ h
      rw [Std.star_assocD16 _ F₀ F] at h₁ ⊢
      rw [CAssnD16.star_congr (F₀.star F) ((CAssnD16.EqOn.refl _ _).star
        (CAssnD16.eqOn_cellA _ _ _ true hv₀ fun _ _ => rfl))] at h₁
      rw [CAssnD16.star_congr (F₀.star F) ((CAssnD16.EqOn.refl _ _).star
        (CAssnD16.eqOn_cellA _ _ _ false hv₀ fun _ _ => rfl))]
      exact .subEffectReg hs μ (.acquire hc μ hb h₁)
        (𝓔.seq_mono (𝓔.acquire_congr _ _ _ fun γ hne => (hv₀ γ (CAssnD16.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @acquire1 hc μ _ _ _ _ _ F₀ _ _ _ _ _ hb _ ih =>
    intro F ξ' r' h
    cases h with
    | acquire hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssnD16.nonempty_right hne)
      have h₁ := ih F _ _ h
      rw [Std.star_assocD16 _ F₀ F] at h₁ ⊢
      rw [CAssnD16.star_congr (F₀.star F) ((CAssnD16.EqOn.refl _ _).star
        (CAssnD16.eqOn_cellA _ _ _ true hv₀ fun _ _ => rfl))] at h₁
      rw [CAssnD16.star_congr (F₀.star F) ((CAssnD16.EqOn.refl _ _).star
        (CAssnD16.eqOn_cellA _ _ _ false hv₀ fun _ _ => rfl))]
      exact .subEffectReg hs μ (.acquire1 hc μ hb h₁)
        (𝓔.seq_mono (𝓔.acquire1_congr _ _ _ fun γ hne => (hv₀ γ (CAssnD16.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @release hc μ _ _ _ _ _ F₀ _ _ _ _ _ _ _ _ hH _ ih =>
    intro F ξ' r' h
    cases h with
    | release hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssnD16.nonempty_right hne)
      have h₁ := ih F _ _ h
      rw [Std.star_assocD16 _ F₀ F] at h₁ ⊢
      rw [CAssnD16.star_congr (F₀.star F) ((CAssnD16.EqOn.refl _ _).star
        (CAssnD16.eqOn_cellA _ _ _ false hv₀ fun _ _ => rfl))] at h₁
      rw [CAssnD16.star_congr (F₀.star F) ((CAssnD16.EqOn.refl _ _).star
        (CAssnD16.eqOn_cellA _ _ _ true hv₀ fun _ _ => rfl))]
      exact .subEffectReg hs μ (.release hc μ hH h₁)
        (𝓔.seq_mono (𝓔.release_congr _ _ _ fun γ hne => (hv₀ γ (CAssnD16.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @destroy hc μ _ _ _ _ _ F₀ _ _ _ _ ih =>
    intro F ξ' r' h
    cases h with
    | destroy hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssnD16.nonempty_right hne)
      have h₁ := ih F _ _ h
      rw [Std.star_assocD16 _ F₀ F] at h₁ ⊢
      rw [CAssnD16.star_congr (F₀.star F) (CAssnD16.eqOn_cellA _ _ _ false hv₀ fun _ _ => rfl)]
      exact .subEffectReg hs μ (.destroy hc μ h₁)
        (𝓔.seq_mono (𝓔.destroy_congr _ _ _ fun γ hne => (hv₀ γ (CAssnD16.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | subEffectReg hc μ _ hle ih =>
    intro F ξ' r' h; exact .subEffectReg hc μ (ih F _ _ h) (𝓔.le_frame F hle)
  | thenReg hc μ _ δ ih =>
    intro F ξ' r' h
    rw [LTyRD16.seq_star]
    exact .thenReg hc μ (ih F _ _ h) δ
  | thenLab hc μ _ δ ih =>
    intro F ξ' t' h
    rw [LTyRD16.seq_star, LTyRD16.seq_star]
    exact .thenLab hc μ (ih F _ _ h) δ
  | @roInv hc μ _ _ _ L P _ _ _ hro F' F₀ δ ih =>
    intro F ξ' r' h
    have h₁ := ih (AssnD16.emp.and F.ceil) _ _ (h.proof_mono fun _ ⟨_, _, hne⟩ => hne)
    rw [LTyRD16.seq_star, LTyRD16.star_assoc, Std.star_assocD16 _ F₀ F, ← LTyRD16.roInv_eq F' F₀ F L,
      ← CAssnD16.roInv_eq P F' F₀ F]
    exact .roInv hc μ h₁ hro F' (F₀.star F) δ
  | eqEffectReg hc => exact absurd hc hE
  | eqEffectLab hc => exact absurd hc hE'
  | _ => exact trivial

end Ref

end SSA
