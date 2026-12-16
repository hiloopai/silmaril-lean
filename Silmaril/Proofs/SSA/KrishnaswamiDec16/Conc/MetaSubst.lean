module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaSubst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaSubst.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

variable {𝓔 : CEffAlgD16 T}

theorem CTmD16.KeepsNames.proof_subst {Γ Δ : Ctx S} {m m' : S.LTy} {h : CTmD16 T Γ m' (.lab m)}
    {M : LTyRD16 T.parts Γ m} (hk : h.KeepsNames M) (σ : Subst Γ Δ) :
    (h.subst σ).KeepsNames (M.substS σ) := by
  intro δ e e' q hq he
  rw [CTmD16.den_subst] at he
  have hq' : q ∈ M.at (I.substEnv σ δ) e := by
    have := hq
    unfold LTyRD16.substS at this
    rwa [LTyRD16.at_map, T.substEnv_eq] at this
  refine (hk _ e e' q hq' he).trans ?_
  exact Finset.union_subset_union_left (Finset.union_subset_union_left (supp_substEnvD16 σ δ))

variable {Sg : SpecsD16 I} {Ax : CAxD16 T}

theorem CDerOnD16.proof_substOK {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hq' : ∀ b, R b .congOpFresh → R b .eqConseq)
    (hlaw : ∀ b, R b .law → CLawD16.SubstClosed 𝓔 Ax) {j : CJudgD16 T 𝓔}
    (h : CDerOnD16 Sg 𝓔 Ax R j) : j.SubstOK Sg Ax R := by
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
    have h' := CDerOnD16.lam hc μ h
    rwa [𝓔.fx_subst] at h'
  | fix hc _ _ ih ih' => intro Δ σ; exact .fix hc (ih Δ σ) (ih' Δ σ)
  | fixTotal hc ρ hρ hwf _ _ ih ih' =>
    intro Δ σ
    have h := ih' _ σ.lift
    simp only [csubst, CTmD16.subst_wk] at h ⊢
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
    simp only [csubst, CTmD16.subst_wk] at h ⊢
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
    simp only [csubst, CTmD16.subst_wk] at h ⊢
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
    exact .opFresh hc μ (v.subst σ) (e.subst σ) hf (.conseq hq μ h (AssnD16.and_fresh_substS _ σ))
  | observe hc μ e hf _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h ⊢
    exact .observe hc μ (e.subst σ) (fun δ hne => by
      rw [RTmD16.fam_substS]
      exact hf _ (CAssnD16.nonempty_of_substS σ (by simp only [csubst]) hne)) h
  | fork hc hΦ hent hP _ _ ih ih' =>
    intro Δ σ
    have h := ih Δ σ
    have h' := ih' _ σ.lift
    simp only [csubst] at h h' ⊢
    exact .fork hc (hΦ.substS σ) (CAssnD16.entails_of_substS σ (by simp only [csubst]) hent)
      (fun δ hne => hP _ (CAssnD16.nonempty_of_substS σ (by simp only [csubst]) hne)) h h'
  | forkTotal hc hΦ hent hP hH _ _ ih ih' =>
    intro Δ σ
    have h := ih Δ σ
    have h' := ih' _ σ.lift
    simp only [csubst] at h h' ⊢
    exact .forkTotal hc (hΦ.substS σ) (CAssnD16.entails_of_substS σ (by simp only [csubst]) hent)
      (fun δ hne => hP _ (CAssnD16.nonempty_of_substS σ (by simp only [csubst]) hne))
      (fun δ hne => hH _ (CAssnD16.nonempty_of_substS σ (by simp only [csubst]) hne)) h h'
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
    exact .newlock hc μ
      (fun δ hne => hR _ (CAssnD16.nonempty_of_substS σ (by simp only [csubst]) hne))
      (fun hμ δ hne => hH hμ _ (CAssnD16.nonempty_of_substS σ (by simp only [csubst]) hne)) h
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
    have h := CDerOnD16.thenReg hc μ (ih Δ σ) (𝓔.subst σ δ)
    simp only [csubst] at h ⊢
    exact h
  | thenLab hc μ _ δ ih =>
    intro Δ σ
    have h := CDerOnD16.thenLab hc μ (ih Δ σ) (𝓔.subst σ δ)
    simp only [csubst] at h ⊢
    exact h
  | roInv hc μ _ hro F' F δ ih =>
    intro Δ σ
    have h := CDerOnD16.roInv hc μ (ih Δ σ) ((𝓔.pred_subst .ro σ _).2 hro) (F'.substS σ) (F.substS σ)
      (𝓔.subst σ δ)
    simp only [csubst] at h ⊢
    exact h

  | eqEffectReg hc μ _ _ _ ih ihe ih' =>
    intro Δ σ; exact .eqEffectReg hc μ (ih Δ σ) (ihe Δ σ) (ih' Δ σ)
  | eqEffectLab hc μ _ hM _ _ ih ihe ih' =>
    intro Δ σ
    exact .eqEffectLab hc μ (ih Δ σ) (LTyRD16.substS_set_eq hM σ) (ihe Δ σ) (ih' Δ σ)
  | reflReg hc _ ih => intro Δ σ; exact .reflReg hc (ih Δ σ)
  | symmReg hc _ ih => intro Δ σ; exact .symmReg hc (ih Δ σ)
  | transReg hc _ _ ih ih' => intro Δ σ; exact .transReg hc (ih Δ σ) (ih' Δ σ)
  | eqConseq hc _ hP ih => intro Δ σ; exact .eqConseq hc (ih Δ σ) (hP.substS σ)
  | eqNarrowReg hc _ hL ih => intro Δ σ; exact .eqNarrowReg hc (ih Δ σ) (hL.substS σ)
  | eqOr hc _ _ ih ih' => intro Δ σ; exact .eqOr hc (ih Δ σ) (ih' Δ σ)
  | eqEx hc _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst, CTmD16.subst_wk] at h ⊢
    exact .eqEx hc h
  | eqMeet hc _ _ ih ih' =>
    intro Δ σ
    simp only [csubst]
    exact .eqMeet hc (ih Δ σ) (ih' Δ σ)
  | eqExLab hc _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst, CTmD16.subst_wk] at h ⊢
    exact .eqExLab hc h
  | eqBot hc =>
    intro Δ σ
    simp only [csubst]
    exact .eqBot hc
  | eqFrameReg hc _ F ih =>
    intro Δ σ
    simp only [csubst]
    exact .eqFrameReg hc (ih Δ σ) (F.substS σ)
  | effReg hc _ hL ih => intro Δ σ; exact .effReg hc (ih Δ σ) (LTyRD16.substS_set_eq hL σ)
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
    exact .effLab hc (ih Δ σ) (LTyRD16.substS_set_eq hL σ) (LTyRD16.substS_set_eq hM σ)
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
      (.eqConseq (hq' _ hc) h (AssnD16.and_fresh_substS _ σ))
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
    simp only [CTmD16.subst, CTmD16.subst_wk, Tm.subst_lift_z] at h ⊢
    exact .arrEta hc h (ih' Δ σ)
  | stoupBetaLab hc _ _ ih ih' =>
    intro Δ σ
    have h' := ih' Δ σ
    simp only [CTmD16.ssubst_subst] at h' ⊢
    exact .stoupBetaLab hc (ih Δ σ) h'
  | arrBeta hc _ _ ih ih' =>
    intro Δ σ
    have h' := ih' Δ σ
    simp only [CTmD16.subst_subst₁] at h' ⊢
    exact .arrBeta hc (ih Δ σ) h'
  | letBeta hc _ _ ih ih' =>
    intro Δ σ
    have h' := ih' Δ σ
    simp only [CTmD16.subst_subst₁] at h' ⊢
    exact .letBeta hc (ih Δ σ) h'
  | prodBeta hc _ _ ih ih' =>
    intro Δ σ
    have h' := ih' Δ σ
    simp only [CTmD16.subst_subst₂] at h' ⊢
    exact .prodBeta hc (ih Δ σ) h'
  | prodEta hc _ _ ih ih' =>
    intro Δ σ
    have h := ih Δ σ
    have h' := ih' Δ σ
    simp only [CTmD16.subst, CTmD16.subst_pair, CTmD16.subst_subst₁] at h h' ⊢
    exact .prodEta hc h h'
  | sumBetaL hc _ _ ih ih' =>
    intro Δ σ
    have h' := ih' Δ σ
    simp only [CTmD16.subst_subst₁] at h' ⊢
    exact .sumBetaL hc (ih Δ σ) h'
  | sumBetaR hc _ _ ih ih' =>
    intro Δ σ
    have h' := ih' Δ σ
    simp only [CTmD16.subst_subst₁] at h' ⊢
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
    simp only [CTmD16.subst, CTmD16.subst_substTop, CTmD16.subst_subst₁, el, er] at h h' ⊢
    exact .sumEta hc h h'
  | stoupBetaReg hc _ _ ih ih' =>
    intro Δ σ
    have h' := ih' Δ σ
    simp only [CTmD16.ssubst_subst] at h' ⊢
    exact .stoupBetaReg hc (ih Δ σ) h'
  | zeroEta hc u _ _ ih ih' => intro Δ σ; exact .zeroEta hc (u.subst σ) (ih Δ σ) (ih' Δ σ)
  | rewrite hc r hvw _ _ ih ih' =>
    intro Δ σ
    have h := ih Δ σ
    have h' := ih' Δ σ
    simp only [CTmD16.subst_subst₁] at h h' ⊢
    exact .rewrite hc (r.subst σ.lift)
      (fun δ hne => by
        rw [I.val_subst, I.val_subst]
        rw [← T.substEnv_eq σ δ]
        exact hvw _ hne) h h'
  | fixBeta hc _ _ ih ih' =>
    intro Δ σ
    have h' := ih' Δ σ
    simp only [CTmD16.ssubst_subst] at h' ⊢
    exact .fixBeta hc (ih Δ σ) h'
  | fixNat hc _ _ ih ih' =>
    intro Δ σ
    have h := ih Δ σ
    have h' := ih' Δ σ
    simp only [CTmD16.subst, CTmD16.ssubst_subst] at h h' ⊢
    exact .fixNat hc h h'
  | fixDiag hc _ _ ih ih' =>
    intro Δ σ
    have h' := ih' Δ σ
    simp only [CTmD16.subst, CTmD16.ssubst_subst] at h' ⊢
    exact .fixDiag hc (ih Δ σ) h'
  | fixUnif hc hp _ _ _ _ _ ihs iht iht' ihh ih =>
    intro Δ σ
    have h := ih Δ σ
    simp only [CTmD16.subst, CTmD16.ssubst_subst] at h ⊢
    exact .fixUnif hc (hp.subst σ) (ihs Δ σ) (iht Δ σ) (iht' Δ σ) (ihh Δ σ) h
  | fixUnifN hc hp hk _ _ _ _ _ ihs iht iht' ihh ih =>
    intro Δ σ
    have h := ih Δ σ
    simp only [CTmD16.subst, CTmD16.ssubst_subst] at h ⊢
    exact .fixUnifN hc (hp.subst σ) (hk.proof_subst σ) (ihs Δ σ) (iht Δ σ) (iht' Δ σ) (ihh Δ σ) h
  | det hc _ hnb _ hdet hnb' _ ih ih' ihe =>
    intro Δ σ
    have h := ihe Δ σ
    rw [CTmD16.choice_subst] at h
    exact .det hc (ih Δ σ) ((𝓔.pred_subst _ σ _).2 hnb) (ih' Δ σ) ((𝓔.pred_subst _ σ _).2 hdet)
      ((𝓔.pred_subst _ σ _).2 hnb') h
  | fixUnique hc ρ hρ hwf _ _ _ ihs iht ih =>
    intro Δ σ
    have ht := iht _ σ.lift
    have h := ih Δ σ
    simp only [csubst, CTmD16.subst_wk, CTmD16.ssubst_subst] at ht h ⊢
    exact .fixUnique hc ρ hρ hwf (ihs Δ σ) ht h
  | congObserve hc e hf _ ih =>
    intro Δ σ
    have h := ih _ σ.lift
    simp only [csubst] at h ⊢
    exact .congObserve hc (e.subst σ) (fun δ hne => by
      rw [RTmD16.fam_substS]
      exact hf _ (CAssnD16.nonempty_of_substS σ (by simp only [csubst]) hne)) h
  | ghostAssnObserve hc r hPP' _ ih =>
    intro Δ σ; exact .ghostAssnObserve hc (r.subst σ.lift) (fun δ => hPP' _) (ih Δ σ)
  | congFork hc hΦ hent hP _ _ ih ih' =>
    intro Δ σ
    have h := ih Δ σ
    have h' := ih' _ σ.lift
    simp only [csubst] at h h' ⊢
    exact .congFork hc (hΦ.substS σ)
      (CAssnD16.entails_of_substS σ (by simp only [csubst]) hent)
      (fun δ hne => hP _ (CAssnD16.nonempty_of_substS σ (by simp only [csubst]) hne)) h h'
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
    exact .congNewlock hc
      (fun δ hne => hR _ (CAssnD16.nonempty_of_substS σ (by simp only [csubst]) hne)) h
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
    refine .law hc (hlaw _ hc σ hl) (fun j' hj' => ?_) (ih Δ σ) (ih' Δ σ)
    obtain ⟨τ, hj⟩ := hj'
    exact (ihT _ hj).apply τ

end Ref

end SSA
