module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaSimAt.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaSimAt.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

variable {𝓔 : Graded.CEffAlg T}

variable {Sg : SpecsD16 I} {Ax : CAx9BA T}

theorem Graded.CDerOn.proof_simAtOK {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hn : R false .narrowReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {j : Graded.CJudg T 𝓔}
    (h : Graded.CDerOn Sg 𝓔 Ax R j) : j.SimAtOK Sg Ax R := by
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
      have h₁ := ih' F.wk _ _ (h'.wkG _)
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
    exact ih (F₀.star F) _ _ (h.mono fun _ hne => CAssnD16.nonempty_right hne)
  | exLab hc μ _ ih =>
    intro F ξ' t' h
    have h₁ := ih F.wk _ _ (h.wkG _)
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
    exact ih (F₀.star F) _ _ (h.mono fun _ hne => CAssnD16.nonempty_right hne)
  | exReg hc μ _ ih =>
    intro F ξ' r' h
    have h₁ := ih F.wk _ _ (h.wkG _)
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
        (hcs.mono fun _ ⟨_, _, hne⟩ => CAssnD16.nonempty_right (CAssnD16.nonempty_right hne))
      rw [CAssnD16.fork_child_pre hΦ (hΦ.of_star_frame hent) hPa₀] at hc₁
      have hc₂ : Graded.CDerOn Sg 𝓔 Ax R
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
        (hcs.mono fun _ ⟨_, _, hne⟩ => CAssnD16.nonempty_right (CAssnD16.nonempty_right hne))
      rw [CAssnD16.fork_child_pre hΦ (hΦ.of_star_frame hent) hPa₀] at hc₁
      have hc₂ : Graded.CDerOn Sg 𝓔 Ax R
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
    have h₁ := ih (AssnD16.emp.and F.ceil) _ _ (h.mono fun _ ⟨_, _, hne⟩ => hne)
    rw [LTyRD16.seq_star, LTyRD16.star_assoc, Std.star_assocD16 _ F₀ F, ← LTyRD16.roInv_eq F' F₀ F L,
      ← CAssnD16.roInv_eq P F' F₀ F]
    exact .roInv hc μ h₁ hro F' (F₀.star F) δ
  | eqEffectReg hc => exact absurd hc hE
  | eqEffectLab hc => exact absurd hc hE'
  | _ => exact trivial

end Ref

end SSA
