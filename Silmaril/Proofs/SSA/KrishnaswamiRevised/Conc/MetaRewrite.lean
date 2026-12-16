module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaRewrite.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRewrite.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

variable {T : ThrModel I}

variable {𝓔 : CEffAlgRev T}

variable {Sg : Specs I} {Ax : CAx T}

theorem CDerOnRev.proof_simOK (hC : 𝓔.ThreadCongr) {R : CRuleRev → Prop} (hs : R .subEffectReg)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {j : CJudgRev T 𝓔}
    (h : CDerOnRev Sg 𝓔 Ax R j) : j.SimOK Sg Ax R := by
  induction h with
  | stoup hc μ => intro t' h; cases h; exact .stoup hc μ
  | fst hc μ _ ih => intro t' h; cases h with | fst h => exact .fst hc μ (ih _ h)
  | snd hc μ _ ih => intro t' h; cases h with | snd h => exact .snd hc μ (ih _ h)
  | pair hc μ _ _ ih ih' =>
    intro t' h; cases h with | pair h h' => exact .pair hc μ (ih _ h) (ih' _ h')
  | top hc μ => intro t' h; cases h; exact .top hc μ
  | lam hc μ _ ih => intro t' h; cases h with | lam h => exact .lam hc μ (ih _ h)
  | fix hc _ _ ih ih' =>
    intro t' h; cases h with | fix h h' => exact .fix hc (ih _ h) (ih' _ h')
  | fixTotal hc ρ hρ hwf _ _ ih ih' =>
    intro t' h
    cases h with | fix h h' => exact .fixTotal hc ρ hρ hwf (ih _ h) (ih' _ (h'.wk _))
  | forgetLab hc _ ih => intro t' h; exact .forgetLab hc (ih _ h)
  | sletLab hc μ _ _ ih ih' =>
    intro t' h; cases h with | slet h h' => exact .sletLab hc μ (ih _ h) (ih' _ h')
  | subLab hc μ _ hM ih => intro t' h; exact .subLab hc μ (ih _ h) hM
  | narrowLab hc μ _ hL ih => intro t' h; exact .narrowLab hc μ (ih _ h) hL
  | meet hc μ _ _ ih ih' => intro t' h; exact .meet hc μ (ih _ h) (ih' _ h)
  | frameLab hc μ _ F ih => intro t' h; exact .frameLab hc μ (ih _ h) F
  | exLab hc μ _ ih => intro t' h; exact .exLab hc μ (ih _ (h.wk _))
  | app hc μ _ v hφ ih =>
    intro r' h
    cases h with
    | app h hv =>
      rw [Assn.subst_congr _ (T.val_congr hv)]
      exact .app hc μ (ih _ h) _ hφ
  | let_ hc μ _ ih =>
    intro r' h
    cases h with
    | let_ hv h =>
      have h₁ := ih _ h
      rw [Assn.eqTop_congr (T.val_congr hv)] at h₁
      exact .let_ hc μ h₁
  | letpair hc μ _ ih =>
    intro r' h
    cases h with
    | letpair hv h =>
      have h₁ := ih _ h
      rw [Assn.pairTop_congr (T.val_congr hv)] at h₁
      exact .letpair hc μ h₁
  | case hc μ _ _ ih ih' =>
    intro r' h
    cases h with
    | case hv h h' =>
      have h₁ := ih _ h
      have h₂ := ih' _ h'
      rw [Assn.inlTop_congr (T.val_congr hv)] at h₁
      rw [Assn.inrTop_congr (T.val_congr hv)] at h₂
      exact .case hc μ h₁ h₂
  | abort hc μ v => intro r' h; cases h; exact .abort hc μ _
  | sletReg hc μ _ _ ih ih' =>
    intro r' h; cases h with | slet h h' => exact .sletReg hc μ (ih _ h) (ih' _ h')
  | conseq hc μ _ hP ih => intro r' h; exact .conseq hc μ (ih _ h) hP
  | narrowReg hc μ _ hL ih => intro r' h; exact .narrowReg hc μ (ih _ h) hL
  | or hc μ _ _ ih ih' => intro r' h; exact .or hc μ (ih _ h) (ih' _ h)
  | bot hc μ => intro r' h; exact .bot hc μ
  | frameReg hc μ _ F ih => intro r' h; exact .frameReg hc μ (ih _ h) F
  | exReg hc μ _ ih => intro r' h; exact .exReg hc μ (ih _ (h.wk _))
  | forgetReg hc _ ih => intro r' h; exact .forgetReg hc (ih _ h)
  | op hc μ v e _ ih =>
    intro r' h
    cases h with
    | op _ hv h =>
      have h₁ := ih _ h
      rw [Spec.postAt_congr _ e hv] at h₁
      rw [Spec.preAt_congr _ e hv]
      exact .subEffectReg hs μ (.op hc μ _ e h₁)
        (𝓔.seq_mono (𝓔.act_congr _ _ _ _ fun γ _ => (hv γ).symm) (𝓔.le_refl _ _))
  | opFresh hc μ v e hf _ ih =>
    intro r' h
    cases h with
    | op _ hv h =>
      have h₁ := ih _ h
      rw [Spec.postAt_congr _ e hv] at h₁
      rw [Spec.preAt_congr _ e hv]
      exact .subEffectReg hs μ (.opFresh hc μ _ e hf h₁)
        (𝓔.seq_mono (𝓔.act_congr _ _ _ _ fun γ _ => (hv γ).symm) (𝓔.le_refl _ _))
  | inhale hc _ ih =>
    intro r' h
    cases h with
    | inhale _ e h => subst e; exact .inhale hc (ih _ h)
  | inhaleTotal hc hav _ ih =>
    intro r' h
    cases h with
    | inhale _ e h => subst e; exact .inhaleTotal hc hav (ih _ h)
  | exhale hc μ e hd _ ih =>
    intro r' h
    cases h with
    | exhale _ eQ h => subst eQ; exact .exhale hc μ e hd (ih _ h)
  | observe hc μ e hf _ ih =>
    intro r' h
    cases h with
    | observe _ eQ h => subst eQ; exact .observe hc μ e hf (ih _ h)
  | new hc μ _ ih => intro r' h; cases h with | new h => exact .new hc μ (ih _ h)
  | fork hc hP _ _ ih ih' =>
    intro r' h
    cases h with
    | fork eP eQ h h' => subst eP; subst eQ; exact .fork hc hP (ih _ h) (ih' _ h')
  | forkTotal hc hP hH _ _ ih ih' =>
    intro r' h
    cases h with
    | fork eP eQ h h' => subst eP; subst eQ; exact .forkTotal hc hP hH (ih _ h) (ih' _ h')
  | join hc _ ih =>
    intro r' h
    cases h with
    | join hv h =>
      rw [handle_congr _ hv]
      exact .subEffectReg hs .part (.join hc (ih _ h))
        (𝓔.seq_mono (hC.joinT _ _ _ fun γ _ => (hv γ).symm) (𝓔.le_refl _ _))
  | joinTotal hc hb _ ih =>
    intro r' h
    cases h with
    | join hv h =>
      rw [handle_congr _ hv]
      exact .subEffectReg hs .tot (.joinTotal hc hb (ih _ h))
        (𝓔.seq_mono (hC.joinT _ _ _ fun γ _ => (hv γ).symm) (𝓔.le_refl _ _))
  | detach hc μ he _ ih =>
    intro r' h
    cases h with
    | detach hv h =>
      rw [handle_congr _ hv]
      exact .subEffectReg hs μ (.detach hc μ he (ih _ h))
        (𝓔.seq_mono (hC.detach _ _ _ fun γ _ => (hv γ).symm) (𝓔.le_refl _ _))
  | newlock hc μ hR hH _ ih =>
    intro r' h
    cases h with
    | newlock eR h => subst eR; exact .newlock hc μ hR hH (ih _ h)
  | acquire hc μ hb _ ih =>
    intro r' h
    cases h with
    | acquire hv h =>
      have h₁ := ih _ h
      rw [heldA_congrRev _ _ _ _ hv] at h₁
      rw [lockA_congrRev _ _ _ _ hv]
      exact .subEffectReg hs μ (.acquire hc μ hb h₁)
        (𝓔.seq_mono (hC.acquire _ _ _ fun γ _ => (hv γ).symm) (𝓔.le_refl _ _))
  | acquire1 hc μ hb _ ih =>
    intro r' h
    cases h with
    | acquire hv h =>
      have h₁ := ih _ h
      rw [heldA_congrRev _ _ _ _ hv] at h₁
      rw [lockA_congrRev _ _ _ _ hv]
      exact .subEffectReg hs μ (.acquire1 hc μ hb h₁)
        (𝓔.seq_mono (hC.acquire1 _ _ _ fun γ _ => (hv γ).symm) (𝓔.le_refl _ _))
  | release hc μ hH _ ih =>
    intro r' h
    cases h with
    | release hv h =>
      have h₁ := ih _ h
      rw [lockA_congrRev _ _ _ _ hv] at h₁
      rw [heldA_congrRev _ _ _ _ hv]
      exact .subEffectReg hs μ (.release hc μ hH h₁)
        (𝓔.seq_mono (hC.release _ _ _ fun γ _ => (hv γ).symm) (𝓔.le_refl _ _))
  | destroy hc μ _ ih =>
    intro r' h
    cases h with
    | destroy hv h =>
      rw [lockA_congrRev _ _ _ _ hv]
      exact .subEffectReg hs μ (.destroy hc μ (ih _ h))
        (𝓔.seq_mono (hC.destroy _ _ _ fun γ _ => (hv γ).symm) (𝓔.le_refl _ _))
  | subEffectReg hc μ _ hle ih => intro r' h; exact .subEffectReg hc μ (ih _ h) hle
  | thenReg hc μ _ δ ih => intro r' h; exact .thenReg hc μ (ih _ h) δ
  | thenLab hc μ _ δ ih => intro t' h; exact .thenLab hc μ (ih _ h) δ
  | roInv hc μ _ hro F' F δ ih => intro r' h; exact .roInv hc μ (ih _ h) hro F' F δ
  | eqEffectReg hc => exact absurd hc hE
  | eqEffectLab hc => exact absurd hc hE'
  | _ => exact trivial

end Ref

end SSA
