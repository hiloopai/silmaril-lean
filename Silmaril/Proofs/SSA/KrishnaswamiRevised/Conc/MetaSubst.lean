module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaSubst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaSubst.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

variable {𝓔 : CEffAlgRev T}

variable {Sg : Specs I} {Ax : CAx T}

theorem CDerOnRev.proof_substOK {R : CRuleRev → Prop} (hq : R .conseq)
    (hq' : R .congOpFresh ∨ R .congNew → R .eqConseq)
    (hlaw : R .law → CLawRev.SubstClosed 𝓔 Ax) {j : CJudgRev T 𝓔}
    (h : CDerOnRev Sg 𝓔 Ax R j) : j.SubstOK Sg Ax R := by
  induction h with
  | stoup hc μ => intro Δ σ; exact .stoup hc μ
  | fst hc μ _ ih => intro Δ σ; exact .fst hc μ (ih Δ σ)
  | snd hc μ _ ih => intro Δ σ; exact .snd hc μ (ih Δ σ)
  | pair hc μ _ _ ih ih' => intro Δ σ; exact .pair hc μ (ih Δ σ) (ih' Δ σ)
  | top hc μ => intro Δ σ; exact .top hc μ
  | lam hc μ _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h ⊢
    have h' := CDerOnRev.lam hc μ h
    rwa [𝓔.fx_subst] at h'
  | fix hc _ _ ih ih' => intro Δ σ; exact .fix hc (ih Δ σ) (ih' Δ σ)
  | fixTotal hc ρ hρ hwf _ _ ih ih' =>
    intro Δ σ
    have h := ih' _ σ.lift
    simp only [csubst, CTm.subst_wk] at h ⊢
    exact .fixTotal hc ρ hρ hwf (ih Δ σ) h
  | forgetLab hc _ ih => intro Δ σ; exact .forgetLab hc (ih Δ σ)
  | sletLab hc μ _ _ ih ih' => intro Δ σ; exact .sletLab hc μ (ih Δ σ) (ih' Δ σ)
  | subLab hc μ _ hM ih => intro Δ σ; exact .subLab hc μ (ih Δ σ) (hM.substS σ)
  | narrowLab hc μ _ hL ih => intro Δ σ; exact .narrowLab hc μ (ih Δ σ) (hL.substS σ)
  | meet hc μ _ _ ih ih' =>
    intro Δ σ
    simp only [csubst]
    exact .meet hc μ (ih Δ σ) (ih' Δ σ)
  | frameLab hc μ _ F ih =>
    intro Δ σ
    simp only [csubst]
    exact .frameLab hc μ (ih Δ σ) (F.substS σ)
  | exLab hc μ _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst, CTm.subst_wk] at h ⊢
    exact .exLab hc μ h
  | app hc μ _ v hφ ih =>
    intro Δ σ
    have h := ih Δ σ
    simp only [csubst] at h ⊢
    exact .app hc μ h (v.subst σ) (by rw [𝓔.fx_subst]; exact hφ)
  | let_ hc μ _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h
    exact .let_ hc μ h
  | letpair hc μ _ ih =>
    intro Δ σ
    have h := ih _ σ.lift.lift
    simp only [csubst] at h
    exact .letpair hc μ h
  | case hc μ _ _ ih ih' =>
    intro Δ σ
    have h := ih _ σ.lift
    have h' := ih' _ σ.lift
    simp only [csubst] at h h' ⊢
    exact .case hc μ h h'
  | abort hc μ v =>
    intro Δ σ
    simp only [csubst]
    exact .abort hc μ (v.subst σ)
  | sletReg hc μ _ _ ih ih' => intro Δ σ; exact .sletReg hc μ (ih Δ σ) (ih' Δ σ)
  | conseq hc μ _ hP ih => intro Δ σ; exact .conseq hc μ (ih Δ σ) (hP.substS σ)
  | narrowReg hc μ _ hL ih => intro Δ σ; exact .narrowReg hc μ (ih Δ σ) (hL.substS σ)
  | or hc μ _ _ ih ih' => intro Δ σ; exact .or hc μ (ih Δ σ) (ih' Δ σ)
  | bot hc μ =>
    intro Δ σ
    simp only [csubst]
    exact .bot hc μ
  | frameReg hc μ _ F ih =>
    intro Δ σ
    simp only [csubst]
    exact .frameReg hc μ (ih Δ σ) (F.substS σ)
  | exReg hc μ _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst, CTm.subst_wk] at h ⊢
    exact .exReg hc μ h
  | forgetReg hc _ ih => intro Δ σ; exact .forgetReg hc (ih Δ σ)
  | op hc μ v e _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h ⊢
    exact .op hc μ (v.subst σ) (e.subst σ) h
  | opFresh hc μ v e hf _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h ⊢
    exact .opFresh hc μ (v.subst σ) (e.subst σ) hf (.conseq hq μ h (Assn.and_fresh_substS _ σ))
  | inhale hc _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h ⊢
    exact .inhale hc h
  | inhaleTotal hc hav _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h ⊢
    exact .inhaleTotal hc (hav.substS σ) h
  | exhale hc μ e hd _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h ⊢
    exact .exhale hc μ (e.subst σ) (fun δ => by rw [RTm.fam_substS]; exact hd _) h
  | observe hc μ e hf _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h ⊢
    exact .observe hc μ (e.subst σ) (fun δ => by rw [RTm.fam_substS]; exact hf _) h
  | new hc μ _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h ⊢
    exact .new hc μ (.conseq hq μ h (Assn.and_fresh_substS _ σ))
  | fork hc hP _ _ ih ih' =>
    intro Δ σ
    have h := ih Δ σ
    have h' := ih' _ σ.lift
    simp only [csubst] at h h' ⊢
    exact .fork hc (fun δ => hP _) h h'
  | forkTotal hc hP hH _ _ ih ih' =>
    intro Δ σ
    have h := ih Δ σ
    have h' := ih' _ σ.lift
    simp only [csubst] at h h' ⊢
    exact .forkTotal hc (fun δ => hP _) (fun δ => hH _) h h'
  | join hc _ ih =>
    intro Δ σ
    have h := ih Δ σ
    simp only [csubst] at h ⊢
    exact .join hc h
  | joinTotal hc hb _ ih =>
    intro Δ σ
    have h := ih Δ σ
    simp only [csubst] at h ⊢
    exact .joinTotal hc hb h
  | detach hc μ he _ ih =>
    intro Δ σ
    have h := ih Δ σ
    simp only [csubst] at h ⊢
    exact .detach hc μ (fun δ => he _) h
  | newlock hc μ hR hH _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h ⊢
    exact .newlock hc μ (fun δ => hR _) (fun hμ δ => hH hμ _) h
  | acquire hc μ hb _ ih =>
    intro Δ σ
    have h := ih Δ σ
    simp only [csubst] at h ⊢
    exact .acquire hc μ hb h
  | acquire1 hc μ hb _ ih =>
    intro Δ σ
    have h := ih Δ σ
    simp only [csubst] at h ⊢
    exact .acquire1 hc μ hb h
  | release hc μ hH _ ih =>
    intro Δ σ
    have h := ih Δ σ
    simp only [csubst] at h ⊢
    exact .release hc μ (fun hμ δ => hH hμ _) h
  | destroy hc μ _ ih =>
    intro Δ σ
    have h := ih Δ σ
    simp only [csubst] at h ⊢
    exact .destroy hc μ h
  | subEffectReg hc μ _ hle ih => intro Δ σ; exact .subEffectReg hc μ (ih Δ σ) (𝓔.le_subst σ hle)
  | thenReg hc μ _ δ ih =>
    intro Δ σ
    have h := CDerOnRev.thenReg hc μ (ih Δ σ) (𝓔.subst σ δ)
    simp only [csubst] at h ⊢
    exact h
  | thenLab hc μ _ δ ih =>
    intro Δ σ
    have h := CDerOnRev.thenLab hc μ (ih Δ σ) (𝓔.subst σ δ)
    simp only [csubst] at h ⊢
    exact h
  | roInv hc μ _ hro F' F δ ih =>
    intro Δ σ
    have h := CDerOnRev.roInv hc μ (ih Δ σ) ((𝓔.pred_subst .ro σ _).2 hro) (F'.substS σ) (F.substS σ)
      (𝓔.subst σ δ)
    simp only [csubst] at h ⊢
    exact h

  | eqEffectReg hc μ _ _ _ ih ihe ih' =>
    intro Δ σ; exact .eqEffectReg hc μ (ih Δ σ) (ihe Δ σ) (ih' Δ σ)
  | eqEffectLab hc μ _ hM _ _ ih ihe ih' =>
    intro Δ σ
    exact .eqEffectLab hc μ (ih Δ σ) (LTyR.substS_set_eq hM σ) (ihe Δ σ) (ih' Δ σ)
  | reflReg hc _ ih => intro Δ σ; exact .reflReg hc (ih Δ σ)
  | symmReg hc _ ih => intro Δ σ; exact .symmReg hc (ih Δ σ)
  | transReg hc _ _ ih ih' => intro Δ σ; exact .transReg hc (ih Δ σ) (ih' Δ σ)
  | eqConseq hc _ hP ih => intro Δ σ; exact .eqConseq hc (ih Δ σ) (hP.substS σ)
  | eqNarrowReg hc _ hL ih => intro Δ σ; exact .eqNarrowReg hc (ih Δ σ) (hL.substS σ)
  | eqOr hc _ _ ih ih' => intro Δ σ; exact .eqOr hc (ih Δ σ) (ih' Δ σ)
  | eqEx hc _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst, CTm.subst_wk] at h ⊢
    exact .eqEx hc h
  | eqMeet hc _ _ ih ih' =>
    intro Δ σ
    simp only [csubst]
    exact .eqMeet hc (ih Δ σ) (ih' Δ σ)
  | eqExLab hc _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst, CTm.subst_wk] at h ⊢
    exact .eqExLab hc h
  | eqBot hc =>
    intro Δ σ
    simp only [csubst]
    exact .eqBot hc
  | eqFrameReg hc _ F ih =>
    intro Δ σ
    simp only [csubst]
    exact .eqFrameReg hc (ih Δ σ) (F.substS σ)
  | effReg hc _ hL ih => intro Δ σ; exact .effReg hc (ih Δ σ) (LTyR.substS_set_eq hL σ)
  | reflLab hc _ ih => intro Δ σ; exact .reflLab hc (ih Δ σ)
  | symmLab hc _ ih => intro Δ σ; exact .symmLab hc (ih Δ σ)
  | transLab hc _ _ ih ih' => intro Δ σ; exact .transLab hc (ih Δ σ) (ih' Δ σ)
  | eqSubLab hc _ hM ih => intro Δ σ; exact .eqSubLab hc (ih Δ σ) (hM.substS σ)
  | eqNarrowLab hc _ hL ih => intro Δ σ; exact .eqNarrowLab hc (ih Δ σ) (hL.substS σ)
  | eqFrameLab hc _ F ih =>
    intro Δ σ
    simp only [csubst]
    exact .eqFrameLab hc (ih Δ σ) (F.substS σ)
  | effLab hc _ hL hM ih =>
    intro Δ σ
    exact .effLab hc (ih Δ σ) (LTyR.substS_set_eq hL σ) (LTyR.substS_set_eq hM σ)
  | congFst hc _ ih => intro Δ σ; exact .congFst hc (ih Δ σ)
  | congSnd hc _ ih => intro Δ σ; exact .congSnd hc (ih Δ σ)
  | congPair hc _ _ ih ih' => intro Δ σ; exact .congPair hc (ih Δ σ) (ih' Δ σ)
  | congLam hc φ _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h ⊢
    exact .congLam hc φ h
  | congFix hc _ _ ih ih' => intro Δ σ; exact .congFix hc (ih Δ σ) (ih' Δ σ)
  | congSletLab hc _ _ ih ih' => intro Δ σ; exact .congSletLab hc (ih Δ σ) (ih' Δ σ)
  | congApp hc _ v ih =>
    intro Δ σ
    have h := ih Δ σ
    simp only [csubst] at h ⊢
    exact .congApp hc h (v.subst σ)
  | congLet hc _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h
    exact .congLet hc h
  | congLetpair hc _ ih =>
    intro Δ σ
    have h := ih _ σ.lift.lift
    simp only [csubst] at h
    exact .congLetpair hc h
  | congOp hc v e _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h ⊢
    exact .congOp hc (v.subst σ) (e.subst σ) h
  | congOpFresh hc v e hf _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h ⊢
    exact .congOpFresh hc (v.subst σ) (e.subst σ) hf
      (.eqConseq (hq' (Or.inl hc)) h (Assn.and_fresh_substS _ σ))
  | congCase hc _ _ ih ih' =>
    intro Δ σ
    have h := ih _ σ.lift
    have h' := ih' _ σ.lift
    simp only [csubst] at h h' ⊢
    exact .congCase hc h h'
  | congSletReg hc _ _ ih ih' => intro Δ σ; exact .congSletReg hc (ih Δ σ) (ih' Δ σ)
  | andBeta1 hc _ _ ih ih' => intro Δ σ; exact .andBeta1 hc (ih Δ σ) (ih' Δ σ)
  | andBeta2 hc _ _ ih ih' => intro Δ σ; exact .andBeta2 hc (ih Δ σ) (ih' Δ σ)
  | andEta hc _ _ ih ih' => intro Δ σ; exact .andEta hc (ih Δ σ) (ih' Δ σ)
  | topEta hc _ _ ih ih' => intro Δ σ; exact .topEta hc (ih Δ σ) (ih' Δ σ)
  | arrEta hc _ _ ih ih' =>
    intro Δ σ
    have h := ih Δ σ
    simp only [CTm.subst, CTm.subst_wk, Tm.subst_lift_z] at h ⊢
    exact .arrEta hc h (ih' Δ σ)
  | stoupBetaLab hc _ _ ih ih' =>
    intro Δ σ
    have h' := ih' Δ σ
    simp only [CTm.ssubst_subst] at h' ⊢
    exact .stoupBetaLab hc (ih Δ σ) h'
  | arrBeta hc _ _ ih ih' =>
    intro Δ σ
    have h' := ih' Δ σ
    simp only [CTm.subst_subst₁] at h' ⊢
    exact .arrBeta hc (ih Δ σ) h'
  | letBeta hc _ _ ih ih' =>
    intro Δ σ
    have h' := ih' Δ σ
    simp only [CTm.subst_subst₁] at h' ⊢
    exact .letBeta hc (ih Δ σ) h'
  | prodBeta hc _ _ ih ih' =>
    intro Δ σ
    have h' := ih' Δ σ
    simp only [CTm.subst_subst₂] at h' ⊢
    exact .prodBeta hc (ih Δ σ) h'
  | prodEta hc _ _ ih ih' =>
    intro Δ σ
    have h := ih Δ σ
    have h' := ih' Δ σ
    simp only [CTm.subst, CTm.subst_pair, CTm.subst_subst₁] at h h' ⊢
    exact .prodEta hc h h'
  | sumBetaL hc _ _ ih ih' =>
    intro Δ σ
    have h' := ih' Δ σ
    simp only [CTm.subst_subst₁] at h' ⊢
    exact .sumBetaL hc (ih Δ σ) h'
  | sumBetaR hc _ _ ih ih' =>
    intro Δ σ
    have h' := ih' Δ σ
    simp only [CTm.subst_subst₁] at h' ⊢
    exact .sumBetaR hc (ih Δ σ) h'
  | sumEta hc _ _ ih ih' =>
    intro Δ σ
    have h := ih Δ σ
    have h' := ih' Δ σ
    have el : ∀ {A B : S.Ty}, Tm.subst σ.lift
        (Tm.inl (.var .z) : Tm S .pure (A :: _) (.sum A B)) = .inl (.var .z) :=
      fun {_ _} => congrArg Tm.inl (Tm.subst_lift_z σ)
    have er : ∀ {A B : S.Ty}, Tm.subst σ.lift
        (Tm.inr (.var .z) : Tm S .pure (B :: _) (.sum A B)) = .inr (.var .z) :=
      fun {_ _} => congrArg Tm.inr (Tm.subst_lift_z σ)
    simp only [CTm.subst, CTm.subst_substTop, CTm.subst_subst₁, el, er] at h h' ⊢
    exact .sumEta hc h h'
  | stoupBetaReg hc _ _ ih ih' =>
    intro Δ σ
    have h' := ih' Δ σ
    simp only [CTm.ssubst_subst] at h' ⊢
    exact .stoupBetaReg hc (ih Δ σ) h'
  | zeroEta hc u _ _ ih ih' => intro Δ σ; exact .zeroEta hc (u.subst σ) (ih Δ σ) (ih' Δ σ)
  | rewrite hc r hvw _ _ ih ih' =>
    intro Δ σ
    have h := ih Δ σ
    have h' := ih' Δ σ
    simp only [CTm.subst_subst₁] at h h' ⊢
    exact .rewrite hc (r.subst σ.lift)
      (fun δ hne => by
        rw [I.val_subst, I.val_subst]
        rw [← T.substEnv_eq σ δ]
        exact hvw _ hne) h h'
  | fixBeta hc _ _ ih ih' =>
    intro Δ σ
    have h' := ih' Δ σ
    simp only [CTm.ssubst_subst] at h' ⊢
    exact .fixBeta hc (ih Δ σ) h'
  | fixNat hc _ _ ih ih' =>
    intro Δ σ
    have h := ih Δ σ
    have h' := ih' Δ σ
    simp only [CTm.subst, CTm.ssubst_subst] at h h' ⊢
    exact .fixNat hc h h'
  | fixDiag hc _ _ ih ih' =>
    intro Δ σ
    have h' := ih' Δ σ
    simp only [CTm.subst, CTm.ssubst_subst] at h' ⊢
    exact .fixDiag hc (ih Δ σ) h'
  | fixUnif hc hp _ _ _ _ _ ihs iht iht' ihh ih =>
    intro Δ σ
    have h := ih Δ σ
    simp only [CTm.subst, CTm.ssubst_subst] at h ⊢
    exact .fixUnif hc (hp.subst σ) (ihs Δ σ) (iht Δ σ) (iht' Δ σ) (ihh Δ σ) h
  | det hc _ hnb _ hdet hnb' _ ih ih' ihe =>
    intro Δ σ
    have h := ihe Δ σ
    rw [CTm.choice_subst] at h
    exact .det hc (ih Δ σ) ((𝓔.pred_subst _ σ _).2 hnb) (ih' Δ σ) ((𝓔.pred_subst _ σ _).2 hdet)
      ((𝓔.pred_subst _ σ _).2 hnb') h
  | fixUnique hc ρ hρ hwf _ _ _ ihs iht ih =>
    intro Δ σ
    have ht := iht _ σ.lift
    have h := ih Δ σ
    simp only [csubst, CTm.subst_wk, CTm.ssubst_subst] at ht h ⊢
    exact .fixUnique hc ρ hρ hwf (ihs Δ σ) ht h
  | congInhale hc _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h ⊢
    exact .congInhale hc h
  | congExhale hc e hd _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h ⊢
    exact .congExhale hc (e.subst σ) (fun δ => by rw [RTm.fam_substS]; exact hd _) h
  | congObserve hc e hf _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h ⊢
    exact .congObserve hc (e.subst σ) (fun δ => by rw [RTm.fam_substS]; exact hf _) h
  | congNew hc _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h ⊢
    exact .congNew hc (.eqConseq (hq' (Or.inr hc)) h (Assn.and_fresh_substS _ σ))
  | ghostAssnInhale hc r hPP' _ ih =>
    intro Δ σ; exact .ghostAssnInhale hc (r.subst σ.lift) (fun δ => hPP' _) (ih Δ σ)
  | ghostAssnExhale hc r hPP' _ ih =>
    intro Δ σ; exact .ghostAssnExhale hc (r.subst σ.lift) (fun δ => hPP' _) (ih Δ σ)
  | ghostAssnObserve hc r hPP' _ ih =>
    intro Δ σ; exact .ghostAssnObserve hc (r.subst σ.lift) (fun δ => hPP' _) (ih Δ σ)
  | congFork hc hP _ _ ih ih' =>
    intro Δ σ
    have h := ih Δ σ
    have h' := ih' _ σ.lift
    simp only [csubst] at h h' ⊢
    exact .congFork hc (fun δ => hP _) h h'
  | congJoin hc _ ih =>
    intro Δ σ
    have h := ih Δ σ
    simp only [csubst] at h ⊢
    exact .congJoin hc h
  | congDetach hc he _ ih =>
    intro Δ σ
    have h := ih Δ σ
    simp only [csubst] at h ⊢
    exact .congDetach hc (fun δ => he _) h
  | congNewlock hc hR _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h ⊢
    exact .congNewlock hc (fun δ => hR _) h
  | congAcquire hc _ ih =>
    intro Δ σ
    have h := ih Δ σ
    simp only [csubst] at h ⊢
    exact .congAcquire hc h
  | congRelease hc _ ih =>
    intro Δ σ
    have h := ih Δ σ
    simp only [csubst] at h ⊢
    exact .congRelease hc h
  | congDestroy hc _ ih =>
    intro Δ σ
    have h := ih Δ σ
    simp only [csubst] at h ⊢
    exact .congDestroy hc h
  | law hc hl _ _ _ ihT ih ih' =>
    intro Δ σ
    refine .law hc (hlaw hc σ hl) (fun j' hj' => ?_) (ih Δ σ) (ih' Δ σ)
    obtain ⟨τ, hj⟩ := hj'
    exact (ihT _ hj).apply τ

end Ref

end SSA
