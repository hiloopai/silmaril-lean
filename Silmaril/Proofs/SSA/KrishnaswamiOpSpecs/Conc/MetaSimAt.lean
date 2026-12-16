module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MetaSimAt.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaSimAt.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

public section

namespace SSA.Specified

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

/-- Two substitutions equal where `φ` holds have lifts equal where `φ` holds of the rest. -/
private theorem lift_eq {Γ Δ : Ctx S} {A : S.Ty} {φ : I.env Δ → Prop} {σ σ' : Subst Γ Δ}
    (hσ : ∀ δ, φ δ → I.substEnv σ δ = I.substEnv σ' δ) (δ : I.env (A :: Δ)) (hδ : φ δ.1) :
    I.substEnv (σ.lift (A := A)) δ = I.substEnv (σ'.lift (A := A)) δ := by
  rw [Interpretation.substEnv_lift', Interpretation.substEnv_lift', hσ δ.1 hδ]

namespace CTm.SimAt

/-- The property of the environment, under a lifted substitution. -/
private theorem lift_of {Γ Δ : Ctx S} {A : S.Ty} {φ : I.env Γ → Prop} {ψ : I.env Δ → Prop}
    {σ : Subst Γ Δ} (hψ : ∀ δ, ψ δ → φ (I.substEnv σ δ)) (δ : I.env (A :: Δ)) (hδ : ψ δ.1) :
    φ (I.substEnv (σ.lift (A := A)) δ).1 := by
  rw [Interpretation.substEnv_lift']
  exact hψ δ.1 hδ

end CTm.SimAt

variable {𝓔 : CEffAlg T}

variable {Sg : OpSpecs T} {Ax : CAx T}

theorem CDerOn.proof_simAtOK {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hn : R false .narrowReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) : CJudg.SimAtOK Sg Ax R j := by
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
      rw [← LTyR.wk_star] at h₁
      exact .lam hc μ h₁
  | fix hc _ _ ih ih' =>
    intro F ξ' t' h; cases h with | fix h h' => exact .fix hc (ih F _ _ h) (ih' F _ _ h')
  | fixTotal hc ρ hρ hwf _ _ ih ih' =>
    intro F ξ' t' h
    cases h with
    | fix h h' =>
      have h₁ := ih' F.wk _ _ (h'.wkG _)
      simp only [LTyR.star_prod, ← LTyR.wk_star, LTyR.lower_star_wk] at h₁
      rw [LTyR.ex_star]
      exact .fixTotal hc ρ hρ hwf (ih F _ _ h) h₁
  | forgetLab hc _ ih => intro F ξ' t' h; exact .forgetLab hc (ih F _ _ h)
  | sletLab hc μ _ _ ih ih' =>
    intro F ξ' t' h; cases h with | slet h h' => exact .sletLab hc μ (ih F _ _ h) (ih' F _ _ h')
  | subLab hc μ _ hM ih => intro F ξ' t' h; exact .subLab hc μ (ih F _ _ h) (hM.star F)
  | narrowLab hc μ _ hL ih => intro F ξ' t' h; exact .narrowLab hc μ (ih F _ _ h) (hL.star F)
  | meet hc μ _ _ ih ih' =>
    intro F ξ' t' h
    rw [LTyR.meet_star]
    exact .meet hc μ (ih F _ _ h) (ih' F _ _ h)
  | frameLab _ μ _ F₀ ih =>
    intro F ξ' t' h
    rw [LTyR.star_assoc, LTyR.star_assoc]
    exact ih (F₀.star F) _ _ (h.mono fun _ hne => CAssn.nonempty_right hne)
  | exLab hc μ _ ih =>
    intro F ξ' t' h
    have h₁ := ih F.wk _ _ (h.wkG _)
    rw [← LTyR.wk_star] at h₁
    rw [LTyR.ex_star]
    exact .exLab hc μ h₁
  | app hc μ _ v hφ ih =>
    intro F ξ' r' h
    cases h with
    | app h hv =>
      rw [CAssn.star_congr F (CAssn.eqOn_subst _ hv)]
      exact .app hc μ (ih F _ _ h) _ hφ
  | let_ hc μ _ ih =>
    intro F ξ' r' h
    cases h with
    | let_ hv h =>
      have h₁ := ih F.wk _ _ h
      rw [CAssn.star_congr F.wk ((CAssn.EqOn.refl _ _).and (CAssn.eqOn_eqTop hv)),
        ← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_eqTop _)] at h₁
      exact .let_ hc μ h₁
  | letpair hc μ _ ih =>
    intro F ξ' r' h
    cases h with
    | letpair hv h =>
      have h₁ := ih F.wk.wk _ _ h
      rw [CAssn.star_congr F.wk.wk ((CAssn.EqOn.refl _ _).and (CAssn.eqOn_pairTop hv)),
        ← LTyR.wk_star, ← LTyR.wk_star, ← Assn.pure_wk₂_eq (Assn.isPure_pairTop _)] at h₁
      exact .letpair hc μ h₁
  | case hc μ _ _ ih ih' =>
    intro F ξ' r' h
    cases h with
    | case hv h h' =>
      have h₁ := ih F.wk _ _ h
      have h₂ := ih' F.wk _ _ h'
      rw [CAssn.star_congr F.wk ((CAssn.EqOn.refl _ _).and (CAssn.eqOn_inlTop hv)),
        ← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inlTop _)] at h₁
      rw [CAssn.star_congr F.wk ((CAssn.EqOn.refl _ _).and (CAssn.eqOn_inrTop hv)),
        ← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inrTop _)] at h₂
      exact .case hc μ h₁ h₂
  | abort hc μ v => intro F ξ' r' h; cases h; exact .abort hc μ _
  | sletReg hc μ _ _ ih ih' =>
    intro F ξ' r' h; cases h with | slet h h' => exact .sletReg hc μ (ih F _ _ h) (ih' F _ _ h')
  | conseq hc μ _ hP ih =>
    intro F ξ' r' h; exact .conseq hc μ (ih F _ _ h) (Assn.star_mono_left hP F)
  | narrowReg hc μ _ hL ih => intro F ξ' r' h; exact .narrowReg hc μ (ih F _ _ h) (hL.star F)
  | or hc μ _ _ ih ih' =>
    intro F ξ' r' h
    rw [Assn.or_star_eq]
    exact .or hc μ (ih F _ _ h) (ih' F _ _ h)
  | bot hc μ =>
    intro F ξ' r' h
    rw [Assn.bot_star_eq]
    exact .bot hc μ
  | frameReg _ μ _ F₀ ih =>
    intro F ξ' r' h
    rw [LTyR.star_assoc, Designated.Ref.star_assoc _ F₀ F]
    exact ih (F₀.star F) _ _ (h.mono fun _ hne => CAssn.nonempty_right hne)
  | exReg hc μ _ ih =>
    intro F ξ' r' h
    have h₁ := ih F.wk _ _ (h.wkG _)
    rw [← LTyR.wk_star] at h₁
    rw [Designated.Ref.ex_star]
    exact .exReg hc μ h₁
  | forgetReg hc _ ih => intro F ξ' r' h; exact .forgetReg hc (ih F _ _ h)
  | @op hc μ _ _ _ _ _ a v e F₀ F' _ _ hside hex _ ih =>
    intro F ξ' r' h
    cases h with
    | op _ hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssn.nonempty_right hne)
      have hv₁ : CAssn.EqOn (fun γ : I.env (_ :: _) => ((F'.star F.wk).sat γ).Nonempty)
          (OpSpec.postAt a v.lg e) (OpSpec.postAt a _ e) :=
        (CAssn.eqOn_postAt a e hv).mono fun _ hne => CAssn.nonempty_right (F := F.wk) hne
      have h₁ := ih F.wk _ _ h
      rw [← LTyR.wk_star, Designated.Ref.star_assoc, CAssn.star_congr (F'.star F.wk) hv₁] at h₁
      rw [Designated.Ref.star_assoc _ F₀ F, CAssn.star_congr (F₀.star F) (CAssn.eqOn_preAt a e hv₀)]
      exact .subEffectReg hs μ (.op hc μ a _ e hside ((hex.frame F).congrOn hv₀) h₁)
        (𝓔.seq_mono (𝓔.act_congr _ _ _ _ fun γ hne => (hv₀ γ (CAssn.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @opFresh hc μ _ _ _ _ _ a v e F₀ F' _ _ hf hside hex _ ih =>
    intro F ξ' r' h
    cases h with
    | op _ hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssn.nonempty_right hne)
      have hv₁ : CAssn.EqOn (fun γ : I.env (_ :: _) => ((F'.star F.wk).sat γ).Nonempty)
          (OpSpec.postAt a v.lg e) (OpSpec.postAt a _ e) :=
        (CAssn.eqOn_postAt a e hv).mono fun _ hne => CAssn.nonempty_right (F := F.wk) hne
      have h₁ := ih F.wk _ _ h
      rw [← LTyR.wk_star, ← Assn.and_pure_star_eq Assn.isPure_fresh, Designated.Ref.star_assoc,
        CAssn.star_congr (F'.star F.wk) hv₁] at h₁
      rw [Designated.Ref.star_assoc _ F₀ F, CAssn.star_congr (F₀.star F) (CAssn.eqOn_preAt a e hv₀)]
      exact .subEffectReg hs μ (.opFresh hc μ a _ e hf hside ((hex.frame F).congrOn hv₀) h₁)
        (𝓔.seq_mono (𝓔.act_congr _ _ _ _ fun γ hne => (hv₀ γ (CAssn.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @observe hc μ _ _ _ _ _ _ F₀ _ _ e hf ho _ ih =>
    intro F ξ' r' h
    cases h with
    | observe _ Q' hQ h =>
      have hQ₀ := fun (γ : I.env (_ :: _)) (hne : ((F₀.star F).sat γ.1).Nonempty) =>
        hQ γ (CAssn.nonempty_right hne)
      have h₁ := ih F.wk _ _ h
      have e₁ := CAssn.star_congr (T := T) (F₀.star F) (CAssn.eqOn_liftA_subst e hQ₀)
      rw [← LTyR.wk_star, ← Assn.pure_assoc_wk'_eq (Assn.isPure_eqTop _), e₁] at h₁
      rw [Designated.Ref.star_assoc _ F₀ F, e₁]
      refine .observe hc μ e (fun γ hne => ?_) (fun γ hne => ?_) h₁
      · rw [← Assn.fam_congr fun a => hQ₀ (γ, a) (CAssn.nonempty_right hne)]
        rw [← e₁] at hne
        exact hf γ (Assn.nonempty_of_star_frame hne)
      · rw [← Assn.fam_congr fun a => hQ₀ (γ, a) (CAssn.nonempty_right hne)]
        rw [← e₁] at hne
        exact ho γ (Assn.nonempty_of_star_frame hne)
  | @fork hc _ _ _ _ P₀ Q₀ F₀ _ φx _ _ εc _ hΦ hent hP _ _ ihc ih =>
    intro F ξ' r' h
    cases h with
    | @fork _ _ _ _ _ _ _ P' Q' _ c' _ _ hPa hPl hQa hQl hcs hrs =>
      have hPa₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hPa γ (CAssn.nonempty_right hne)
      have hQa₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hQa γ (CAssn.nonempty_right hne)
      have e₁ := CAssn.star_congr (F₀.star F) (CAssn.eqOn_assn hPa₀)
      -- the child, beside the pure facts of the precondition
      have hc₁ := ihc (Assn.emp.and (P₀.assn.star (F₀.star F)).ceil) _ _
        (hcs.mono fun _ ⟨_, _, hne⟩ => CAssn.nonempty_right (CAssn.nonempty_right hne))
      rw [CAssn.fork_child_pre hΦ (hΦ.of_star_frame hent) hPa₀] at hc₁
      have hc₂ : CDerOn Sg 𝓔 Ax R
          (.reg .part (.arr .unit ((obsAny T (.unit :: _)).star Q'.wk.assn) φx) c'
            (((Designated.Ref.obsA T _ Q₀.lv ∅).star P'.assn).and (P'.assn.star (F₀.star F)).ceil) εc) :=
        .narrowReg hn .part hc₁
          (SubD.arr (CAssn.fork_child_post fun γ hne => hQa₀ γ (CAssn.nonempty_right hne))
            (Fx.le_refl _))
      rw [hQl] at hc₂
      -- the parent
      have h₁ := ih F.wk _ _ hrs
      rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq, CAssn.star_congr (F₀.star F).wk
        (CAssn.eqOn_handle (Q := Q₀.wk) (Q' := Q'.wk) (fun _ _ => rfl)
          fun γ hne => hQa₀ γ.1 hne)] at h₁
      rw [Designated.Ref.star_assoc _ F₀ F, e₁]
      refine .fork hc (Assn.isPure_ceil _) (Assn.entails_ceil _) (fun γ hne => ?_) hc₂ h₁
      rw [← hPa₀ γ (CAssn.nonempty_right hne)]
      rw [← e₁] at hne
      exact hP γ (Assn.nonempty_of_star_frame hne)
  | @forkTotal hc _ _ _ _ P₀ Q₀ F₀ _ φx _ _ εc _ hΦ hent hP hH _ _ ihc ih =>
    intro F ξ' r' h
    cases h with
    | @fork _ _ _ _ _ _ _ P' Q' _ c' _ _ hPa hPl hQa hQl hcs hrs =>
      have hPa₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hPa γ (CAssn.nonempty_right hne)
      have hQa₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hQa γ (CAssn.nonempty_right hne)
      have e₁ := CAssn.star_congr (F₀.star F) (CAssn.eqOn_assn hPa₀)
      have hc₁ := ihc (Assn.emp.and (P₀.assn.star (F₀.star F)).ceil) _ _
        (hcs.mono fun _ ⟨_, _, hne⟩ => CAssn.nonempty_right (CAssn.nonempty_right hne))
      rw [CAssn.fork_child_pre hΦ (hΦ.of_star_frame hent) hPa₀] at hc₁
      have hc₂ : CDerOn Sg 𝓔 Ax R
          (.reg .tot (.arr .unit ((Designated.Ref.obsA T (.unit :: _) Q₀.lv ∅).star Q'.wk.assn) φx) c'
            (((Designated.Ref.obsA T _ Q₀.lv ∅).star P'.assn).and (P'.assn.star (F₀.star F)).ceil) εc) :=
        .narrowReg hn .tot hc₁
          (SubD.arr (CAssn.fork_child_post fun γ hne => hQa₀ γ (CAssn.nonempty_right hne))
            (Fx.le_refl _))
      rw [hQl] at hc₂
      have h₁ := ih F.wk _ _ hrs
      rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq, CAssn.star_congr (F₀.star F).wk
        (CAssn.eqOn_handle (Q := Q₀.wk) (Q' := Q'.wk) (fun _ _ => rfl)
          fun γ hne => hQa₀ γ.1 hne)] at h₁
      rw [Designated.Ref.star_assoc _ F₀ F, e₁]
      refine .forkTotal hc (Assn.isPure_ceil _) (Assn.entails_ceil _) (fun γ hne => ?_)
        (fun γ hne => ?_) hc₂ h₁
      · rw [← hPa₀ γ (CAssn.nonempty_right hne)]
        rw [← e₁] at hne
        exact hP γ (Assn.nonempty_of_star_frame hne)
      · rw [← hPa₀ γ (CAssn.nonempty_right hne)]
        rw [← e₁] at hne
        exact hH γ (Assn.nonempty_of_star_frame hne)
  | @join hc _ _ _ _ _ F₀ _ _ _ _ ih =>
    intro F ξ' r' h
    cases h with
    | join hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssn.nonempty_right hne)
      have h₁ := ih F _ _ h
      rw [Designated.Ref.star_assoc _ F₀ F] at h₁ ⊢
      rw [CAssn.star_congr (F₀.star F) (CAssn.eqOn_handle hv₀ fun _ _ => rfl)]
      exact .subEffectReg hs .part (.join hc h₁)
        (𝓔.seq_mono (𝓔.joinT_congr _ _ _ fun γ hne => (hv₀ γ (CAssn.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @joinTotal hc _ _ _ _ _ F₀ _ _ _ _ _ hb _ ih =>
    intro F ξ' r' h
    cases h with
    | join hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssn.nonempty_right hne)
      have h₁ := ih F _ _ h
      rw [Designated.Ref.star_assoc _ F₀ F] at h₁ ⊢
      rw [CAssn.star_congr (F₀.star F)
        ((CAssn.EqOn.refl _ _).star (CAssn.eqOn_handle hv₀ fun _ _ => rfl))]
      exact .subEffectReg hs .tot (.joinTotal hc hb h₁)
        (𝓔.seq_mono (𝓔.joinT_congr _ _ _ fun γ hne => (hv₀ γ (CAssn.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @detach hc μ _ _ _ _ _ F₀ _ _ _ he _ ih =>
    intro F ξ' r' h
    cases h with
    | detach hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssn.nonempty_right hne)
      rw [Designated.Ref.star_assoc _ F₀ F,
        CAssn.star_congr (F₀.star F) (CAssn.eqOn_handle hv₀ fun _ _ => rfl)]
      exact .subEffectReg hs μ (.detach hc μ he (ih F _ _ h))
        (𝓔.seq_mono (𝓔.detach_congr _ _ _ fun γ hne => (hv₀ γ (CAssn.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @newlock hc μ _ _ _ _ R₀ F₀ _ _ hR' hH _ ih =>
    intro F ξ' r' h
    cases h with
    | newlock R' hR hRl h =>
      have hR₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hR γ (CAssn.nonempty_right hne)
      have h₁ := ih F.wk _ _ h
      rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq, CAssn.star_congr (F₀.star F).wk
        (CAssn.eqOn_cellA 1 one_pos (le_refl 1) false (R := R₀.wk) (R' := R'.wk)
          (fun _ _ => rfl) fun γ hne => hR₀ γ.1 hne)] at h₁
      have e₁ := CAssn.star_congr (F₀.star F) (CAssn.eqOn_assn hR₀)
      rw [Designated.Ref.star_assoc _ F₀ F, e₁]
      refine .newlock hc μ (fun γ hne => ?_) (fun hμ γ hne => ?_) h₁
      · rw [← hR₀ γ (CAssn.nonempty_right hne)]
        rw [← e₁] at hne
        exact hR' γ (Assn.nonempty_of_star_frame hne)
      · rw [← hR₀ γ (CAssn.nonempty_right hne)]
        rw [← e₁] at hne
        exact hH hμ γ (Assn.nonempty_of_star_frame hne)
  | @acquire hc μ _ _ _ _ _ F₀ _ _ _ _ _ _ _ _ hb _ ih =>
    intro F ξ' r' h
    cases h with
    | acquire hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssn.nonempty_right hne)
      have h₁ := ih F _ _ h
      rw [Designated.Ref.star_assoc _ F₀ F] at h₁ ⊢
      rw [CAssn.star_congr (F₀.star F) ((CAssn.EqOn.refl _ _).star
        (CAssn.eqOn_cellA _ _ _ true hv₀ fun _ _ => rfl))] at h₁
      rw [CAssn.star_congr (F₀.star F) ((CAssn.EqOn.refl _ _).star
        (CAssn.eqOn_cellA _ _ _ false hv₀ fun _ _ => rfl))]
      exact .subEffectReg hs μ (.acquire hc μ hb h₁)
        (𝓔.seq_mono (𝓔.acquire_congr _ _ _ fun γ hne => (hv₀ γ (CAssn.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @acquire1 hc μ _ _ _ _ _ F₀ _ _ _ _ _ hb _ ih =>
    intro F ξ' r' h
    cases h with
    | acquire hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssn.nonempty_right hne)
      have h₁ := ih F _ _ h
      rw [Designated.Ref.star_assoc _ F₀ F] at h₁ ⊢
      rw [CAssn.star_congr (F₀.star F) ((CAssn.EqOn.refl _ _).star
        (CAssn.eqOn_cellA _ _ _ true hv₀ fun _ _ => rfl))] at h₁
      rw [CAssn.star_congr (F₀.star F) ((CAssn.EqOn.refl _ _).star
        (CAssn.eqOn_cellA _ _ _ false hv₀ fun _ _ => rfl))]
      exact .subEffectReg hs μ (.acquire1 hc μ hb h₁)
        (𝓔.seq_mono (𝓔.acquire1_congr _ _ _ fun γ hne => (hv₀ γ (CAssn.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @release hc μ _ _ _ _ _ F₀ _ _ _ _ _ _ _ _ hH _ ih =>
    intro F ξ' r' h
    cases h with
    | release hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssn.nonempty_right hne)
      have h₁ := ih F _ _ h
      rw [Designated.Ref.star_assoc _ F₀ F] at h₁ ⊢
      rw [CAssn.star_congr (F₀.star F) ((CAssn.EqOn.refl _ _).star
        (CAssn.eqOn_cellA _ _ _ false hv₀ fun _ _ => rfl))] at h₁
      rw [CAssn.star_congr (F₀.star F) ((CAssn.EqOn.refl _ _).star
        (CAssn.eqOn_cellA _ _ _ true hv₀ fun _ _ => rfl))]
      exact .subEffectReg hs μ (.release hc μ hH h₁)
        (𝓔.seq_mono (𝓔.release_congr _ _ _ fun γ hne => (hv₀ γ (CAssn.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | @destroy hc μ _ _ _ _ _ F₀ _ _ _ _ ih =>
    intro F ξ' r' h
    cases h with
    | destroy hv h =>
      have hv₀ := fun γ (hne : ((F₀.star F).sat γ).Nonempty) => hv γ (CAssn.nonempty_right hne)
      have h₁ := ih F _ _ h
      rw [Designated.Ref.star_assoc _ F₀ F] at h₁ ⊢
      rw [CAssn.star_congr (F₀.star F) (CAssn.eqOn_cellA _ _ _ false hv₀ fun _ _ => rfl)]
      exact .subEffectReg hs μ (.destroy hc μ h₁)
        (𝓔.seq_mono (𝓔.destroy_congr _ _ _ fun γ hne => (hv₀ γ (CAssn.nonempty_right hne)).symm)
          (𝓔.le_refl _ _))
  | subEffectReg hc μ _ hle ih =>
    intro F ξ' r' h; exact .subEffectReg hc μ (ih F _ _ h) (𝓔.le_frame F hle)
  | thenReg hc μ _ δ ih =>
    intro F ξ' r' h
    rw [LTyR.seq_star]
    exact .thenReg hc μ (ih F _ _ h) δ
  | thenLab hc μ _ δ ih =>
    intro F ξ' t' h
    rw [LTyR.seq_star, LTyR.seq_star]
    exact .thenLab hc μ (ih F _ _ h) δ
  | @roInv hc μ _ _ _ L P _ _ _ hro F' F₀ δ ih =>
    intro F ξ' r' h
    have h₁ := ih (Assn.emp.and F.ceil) _ _ (h.mono fun _ ⟨_, _, hne⟩ => hne)
    rw [LTyR.seq_star, LTyR.star_assoc, Designated.Ref.star_assoc _ F₀ F, ← LTyR.roInv_eq F' F₀ F L,
      ← CAssn.roInv_eq P F' F₀ F]
    exact .roInv hc μ h₁ hro F' (F₀.star F) δ
  | eqEffectReg hc => exact absurd hc hE
  | eqEffectLab hc => exact absurd hc hE'
  | _ => exact trivial

end Ref

end SSA.Specified
