module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaSubst.Defs

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaSubst.lean`
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

attribute [local csubst] MSubst.liftC_all MSubst.liftG_all MSubst.liftC_val MSubst.liftG_val

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T}

theorem CJudg.SubstOK.proof_apply {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T} {R : Bool → CRule → Prop} {j : CJudg T 𝓔}
    (h : CJudg.SubstOK 𝒪 Ax R j) {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) :
    CDerOn 𝒪 𝓔 Ax R (j.subst σ) := by
  cases j <;> exact h Δ ζ σ

variable {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

theorem CDerOn.proof_substOK {R : Bool → CRule → Prop} (hq : R false .conseq)
    (hq' : ∀ b, R b .congOpFresh → R b .eqConseq)
    (hlaw : ∀ b, R b .law → Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) {j : CJudg T 𝓔}
    (h : CDerOn 𝒪 𝓔 Ax R j) : CJudg.SubstOK 𝒪 Ax R j := by
  induction h with
  | stoup hc μ => intro Δ ζ σ; exact .stoup hc μ
  | fst hc μ _ ih => intro Δ ζ σ; exact .fst hc μ (ih Δ ζ σ)
  | snd hc μ _ ih => intro Δ ζ σ; exact .snd hc μ (ih Δ ζ σ)
  | pair hc μ _ _ ih ih' => intro Δ ζ σ; exact .pair hc μ (ih Δ ζ σ) (ih' Δ ζ σ)
  | top hc μ => intro Δ ζ σ; exact .top hc μ
  | lam hc μ _ ih =>
    intro Δ ζ σ
    have h := ih _ _ σ.liftC
    simp only [csubst] at h ⊢
    have h' := CDerOn.lam hc μ h
    rwa [𝓔.fx_subst] at h'
  | fix hc _ _ ih ih' => intro Δ ζ σ; exact .fix hc (ih Δ ζ σ) (ih' Δ ζ σ)
  | fixTotal hc ρ hρ hwf _ _ ih ih' =>
    intro Δ ζ σ
    have h := ih' _ _ σ.liftG
    simp only [csubst, CTm.subst_wkG] at h ⊢
    exact .fixTotal hc ρ hρ hwf (ih Δ ζ σ) h
  | forgetLab hc _ ih => intro Δ ζ σ; exact .forgetLab hc (ih Δ ζ σ)
  | sletLab hc μ _ _ ih ih' => intro Δ ζ σ; exact .sletLab hc μ (ih Δ ζ σ) (ih' Δ ζ σ)
  | subLab hc μ _ hM ih => intro Δ ζ σ; exact .subLab hc μ (ih Δ ζ σ) (hM.substS σ.all)
  | narrowLab hc μ _ hL ih => intro Δ ζ σ; exact .narrowLab hc μ (ih Δ ζ σ) (hL.substS σ.all)
  | meet hc μ _ _ ih ih' =>
    intro Δ ζ σ
    simp only [csubst]
    exact .meet hc μ (ih Δ ζ σ) (ih' Δ ζ σ)
  | frameLab hc μ _ F ih =>
    intro Δ ζ σ
    simp only [csubst]
    exact .frameLab hc μ (ih Δ ζ σ) (F.substS σ.all)
  | exLab hc μ _ ih =>
    intro Δ ζ σ
    have h := ih _ _ σ.liftG
    simp only [csubst, CTm.subst_wkG] at h ⊢
    exact .exLab hc μ h
  | app hc μ _ v hφ ih =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    simp only [csubst] at h ⊢
    exact .app hc μ h (v.subst σ.val) (by rw [𝓔.fx_subst]; exact hφ)
  | let_ hc μ _ ih =>
    intro Δ ζ σ
    have h := ih _ _ σ.liftC
    simp only [csubst] at h
    exact .let_ hc μ h
  | letpair hc μ _ ih =>
    intro Δ ζ σ
    have h := ih _ _ σ.liftC.liftC
    simp only [csubst] at h
    exact .letpair hc μ h
  | case hc μ _ _ ih ih' =>
    intro Δ ζ σ
    have h := ih _ _ σ.liftC
    have h' := ih' _ _ σ.liftC
    simp only [csubst] at h h' ⊢
    exact .case hc μ h h'
  | abort hc μ v =>
    intro Δ ζ σ
    simp only [csubst]
    exact .abort hc μ (v.subst σ.val)
  | sletReg hc μ _ _ ih ih' => intro Δ ζ σ; exact .sletReg hc μ (ih Δ ζ σ) (ih' Δ ζ σ)
  | conseq hc μ _ hP ih => intro Δ ζ σ; exact .conseq hc μ (ih Δ ζ σ) (hP.substS σ.all)
  | narrowReg hc μ _ hL ih => intro Δ ζ σ; exact .narrowReg hc μ (ih Δ ζ σ) (hL.substS σ.all)
  | or hc μ _ _ ih ih' => intro Δ ζ σ; exact .or hc μ (ih Δ ζ σ) (ih' Δ ζ σ)
  | bot hc μ =>
    intro Δ ζ σ
    simp only [csubst]
    exact .bot hc μ
  | frameReg hc μ _ F ih =>
    intro Δ ζ σ
    simp only [csubst]
    exact .frameReg hc μ (ih Δ ζ σ) (F.substS σ.all)
  | exReg hc μ _ ih =>
    intro Δ ζ σ
    have h := ih _ _ σ.liftG
    simp only [csubst, CTm.subst_wkG] at h ⊢
    exact .exReg hc μ h
  | forgetReg hc _ ih => intro Δ ζ σ; exact .forgetReg hc (ih Δ ζ σ)
  | op hc μ a v e hside hex _ ih =>
    intro Δ ζ σ
    have h := ih _ _ σ.liftC
    have hex' := hex.substS σ.all
    simp only [csubst] at h hex' ⊢
    exact .op hc μ (a.subst σ.all) (v.subst σ.val) (e.subst σ.all) (fun _ => hside _) hex' h
  | opFresh hc μ a v e hf hside hex _ ih =>
    intro Δ ζ σ
    have h := ih _ _ σ.liftC
    have hex' := hex.substS σ.all
    simp only [csubst] at h hex' ⊢
    exact .opFresh hc μ (a.subst σ.all) (v.subst σ.val) (e.subst σ.all) hf (fun _ => hside _)
        hex' (.conseq hq μ h (Assn.and_fresh_substS _ σ.all))
  | observe hc μ e hf ho _ ih =>
    intro Δ ζ σ
    have h := ih _ _ σ.liftG
    simp only [csubst] at h ⊢
    exact .observe hc μ (e.subst σ.all) (fun δ hne => by
      rw [RTm.fam_substS]
      exact hf _ (CAssn.nonempty_of_substS σ.all (by simp only [csubst]) hne)) (fun δ hne => by
      rw [RTm.fam_substS]
      exact ho _ (CAssn.nonempty_of_substS σ.all (by simp only [csubst]) hne)) h
  | fork hc hΦ hent hP _ _ ih ih' =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    have h' := ih' _ _ σ.liftC
    simp only [csubst] at h h' ⊢
    exact .fork hc (hΦ.substS σ.all) (CAssn.entails_of_substS σ.all (by simp only [csubst]) hent)
      (fun δ hne => hP _ (CAssn.nonempty_of_substS σ.all (by simp only [csubst]) hne)) h h'
  | forkTotal hc hΦ hent hP hH _ _ ih ih' =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    have h' := ih' _ _ σ.liftC
    simp only [csubst] at h h' ⊢
    exact .forkTotal hc (hΦ.substS σ.all) (CAssn.entails_of_substS σ.all (by simp only [csubst])
        hent)
      (fun δ hne => hP _ (CAssn.nonempty_of_substS σ.all (by simp only [csubst]) hne))
      (fun δ hne => hH _ (CAssn.nonempty_of_substS σ.all (by simp only [csubst]) hne)) h h'
  | join hc _ ih =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    simp only [csubst] at h ⊢
    exact .join hc h
  | joinTotal hc hb _ ih =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    simp only [csubst] at h ⊢
    exact .joinTotal hc hb h
  | detach hc μ he _ ih =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    simp only [csubst] at h ⊢
    exact .detach hc μ (fun δ => he _) h
  | newlock hc μ hR hH _ ih =>
    intro Δ ζ σ
    have h := ih _ _ σ.liftC
    simp only [csubst] at h ⊢
    exact .newlock hc μ
      (fun δ hne => hR _ (CAssn.nonempty_of_substS σ.all (by simp only [csubst]) hne))
      (fun hμ δ hne => hH hμ _ (CAssn.nonempty_of_substS σ.all (by simp only [csubst]) hne)) h
  | acquire hc μ hb _ ih =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    simp only [csubst] at h ⊢
    exact .acquire hc μ hb h
  | acquire1 hc μ hb _ ih =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    simp only [csubst] at h ⊢
    exact .acquire1 hc μ hb h
  | release hc μ hH _ ih =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    simp only [csubst] at h ⊢
    exact .release hc μ (fun hμ δ => hH hμ _) h
  | destroy hc μ _ ih =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    simp only [csubst] at h ⊢
    exact .destroy hc μ h
  | subEffectReg hc μ _ hle ih =>
    intro Δ ζ σ; exact .subEffectReg hc μ (ih Δ ζ σ) (𝓔.le_subst σ.all hle)
  | thenReg hc μ _ δ ih =>
    intro Δ ζ σ
    have h := CDerOn.thenReg hc μ (ih Δ ζ σ) (𝓔.subst σ.all δ)
    simp only [csubst] at h ⊢
    exact h
  | thenLab hc μ _ δ ih =>
    intro Δ ζ σ
    have h := CDerOn.thenLab hc μ (ih Δ ζ σ) (𝓔.subst σ.all δ)
    simp only [csubst] at h ⊢
    exact h
  | roInv hc _ hro F' F hlf δ ih =>
    intro Δ ζ σ
    have h := CDerOn.roInv hc (ih Δ ζ σ) ((𝓔.pred_subst .ro σ.all _).2 hro) (F'.substS σ.all)
        (F.substS σ.all) (hlf.map _ _)
      (𝓔.subst σ.all δ)
    simp only [csubst] at h ⊢
    exact h
  | roInvTot hc _ hro hlf F' F δ ih =>
    intro Δ ζ σ
    have h := CDerOn.roInvTot hc (ih Δ ζ σ) ((𝓔.pred_subst .ro σ.all _).2 hro)
      (LTyR.LocksetFree.map _ _ hlf) (F'.substS σ.all) (F.substS σ.all) (𝓔.subst σ.all δ)
    simp only [csubst] at h ⊢
    exact h

  | eqEffectReg hc μ _ _ _ ih ihe ih' =>
    intro Δ ζ σ; exact .eqEffectReg hc μ (ih Δ ζ σ) (ihe Δ ζ σ) (ih' Δ ζ σ)
  | eqEffectLab hc μ _ hM _ _ ih ihe ih' =>
    intro Δ ζ σ
    exact .eqEffectLab hc μ (ih Δ ζ σ) (LTyR.substS_set_eq hM σ.all) (ihe Δ ζ σ) (ih' Δ ζ σ)
  | reflReg hc _ ih => intro Δ ζ σ; exact .reflReg hc (ih Δ ζ σ)
  | symmReg hc _ ih => intro Δ ζ σ; exact .symmReg hc (ih Δ ζ σ)
  | transReg hc _ _ ih ih' => intro Δ ζ σ; exact .transReg hc (ih Δ ζ σ) (ih' Δ ζ σ)
  | eqConseq hc _ hP ih => intro Δ ζ σ; exact .eqConseq hc (ih Δ ζ σ) (hP.substS σ.all)
  | eqNarrowReg hc _ hL ih => intro Δ ζ σ; exact .eqNarrowReg hc (ih Δ ζ σ) (hL.substS σ.all)
  | eqOr hc _ _ ih ih' => intro Δ ζ σ; exact .eqOr hc (ih Δ ζ σ) (ih' Δ ζ σ)
  | eqEx hc _ ih =>
    intro Δ ζ σ
    have h := ih _ _ σ.liftG
    simp only [csubst, CTm.subst_wkG] at h ⊢
    exact .eqEx hc h
  | eqMeet hc _ _ ih ih' =>
    intro Δ ζ σ
    simp only [csubst]
    exact .eqMeet hc (ih Δ ζ σ) (ih' Δ ζ σ)
  | eqExLab hc _ ih =>
    intro Δ ζ σ
    have h := ih _ _ σ.liftG
    simp only [csubst, CTm.subst_wkG] at h ⊢
    exact .eqExLab hc h
  | eqBot hc =>
    intro Δ ζ σ
    simp only [csubst]
    exact .eqBot hc
  | eqFrameReg hc _ F ih =>
    intro Δ ζ σ
    simp only [csubst]
    exact .eqFrameReg hc (ih Δ ζ σ) (F.substS σ.all)
  | effReg hc _ hL ih => intro Δ ζ σ; exact .effReg hc (ih Δ ζ σ) (LTyR.substS_set_eq hL σ.all)
  | reflLab hc _ ih => intro Δ ζ σ; exact .reflLab hc (ih Δ ζ σ)
  | symmLab hc _ ih => intro Δ ζ σ; exact .symmLab hc (ih Δ ζ σ)
  | transLab hc _ _ ih ih' => intro Δ ζ σ; exact .transLab hc (ih Δ ζ σ) (ih' Δ ζ σ)
  | eqSubLab hc _ hM ih => intro Δ ζ σ; exact .eqSubLab hc (ih Δ ζ σ) (hM.substS σ.all)
  | eqNarrowLab hc _ hL ih => intro Δ ζ σ; exact .eqNarrowLab hc (ih Δ ζ σ) (hL.substS σ.all)
  | eqFrameLab hc _ F ih =>
    intro Δ ζ σ
    simp only [csubst]
    exact .eqFrameLab hc (ih Δ ζ σ) (F.substS σ.all)
  | effLab hc _ hL hM ih =>
    intro Δ ζ σ
    exact .effLab hc (ih Δ ζ σ) (LTyR.substS_set_eq hL σ.all) (LTyR.substS_set_eq hM σ.all)
  | congFst hc _ ih => intro Δ ζ σ; exact .congFst hc (ih Δ ζ σ)
  | congSnd hc _ ih => intro Δ ζ σ; exact .congSnd hc (ih Δ ζ σ)
  | congPair hc _ _ ih ih' => intro Δ ζ σ; exact .congPair hc (ih Δ ζ σ) (ih' Δ ζ σ)
  | congLam hc φ _ ih =>
    intro Δ ζ σ
    have h := ih _ _ σ.liftC
    simp only [csubst] at h ⊢
    exact .congLam hc φ h
  | congFix hc _ _ ih ih' => intro Δ ζ σ; exact .congFix hc (ih Δ ζ σ) (ih' Δ ζ σ)
  | congSletLab hc _ _ ih ih' => intro Δ ζ σ; exact .congSletLab hc (ih Δ ζ σ) (ih' Δ ζ σ)
  | congApp hc _ v ih =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    simp only [csubst] at h ⊢
    exact .congApp hc h (v.subst σ.val)
  | congLet hc _ ih =>
    intro Δ ζ σ
    have h := ih _ _ σ.liftC
    simp only [csubst] at h
    exact .congLet hc h
  | congLetpair hc _ ih =>
    intro Δ ζ σ
    have h := ih _ _ σ.liftC.liftC
    simp only [csubst] at h
    exact .congLetpair hc h
  | congOp hc a v e hside hex _ ih =>
    intro Δ ζ σ
    have h := ih _ _ σ.liftC
    have hex' := hex.substS σ.all
    simp only [csubst] at h hex' ⊢
    exact .congOp hc (a.subst σ.all) (v.subst σ.val) (e.subst σ.all) (fun _ => hside _) hex' h
  | congOpFresh hc a v e hf hside hex _ ih =>
    intro Δ ζ σ
    have h := ih _ _ σ.liftC
    have hex' := hex.substS σ.all
    simp only [csubst] at h hex' ⊢
    exact .congOpFresh hc (a.subst σ.all) (v.subst σ.val) (e.subst σ.all) hf (fun _ => hside _)
      hex' (.eqConseq (hq' _ hc) h (Assn.and_fresh_substS _ σ.all))
  | congCase hc _ _ ih ih' =>
    intro Δ ζ σ
    have h := ih _ _ σ.liftC
    have h' := ih' _ _ σ.liftC
    simp only [csubst] at h h' ⊢
    exact .congCase hc h h'
  | congSletReg hc _ _ ih ih' => intro Δ ζ σ; exact .congSletReg hc (ih Δ ζ σ) (ih' Δ ζ σ)
  | andBeta1 hc _ _ ih ih' => intro Δ ζ σ; exact .andBeta1 hc (ih Δ ζ σ) (ih' Δ ζ σ)
  | andBeta2 hc _ _ ih ih' => intro Δ ζ σ; exact .andBeta2 hc (ih Δ ζ σ) (ih' Δ ζ σ)
  | andEta hc _ _ ih ih' => intro Δ ζ σ; exact .andEta hc (ih Δ ζ σ) (ih' Δ ζ σ)
  | topEta hc _ _ ih ih' => intro Δ ζ σ; exact .topEta hc (ih Δ ζ σ) (ih' Δ ζ σ)
  | arrEta hc _ _ ih ih' =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    simp only [CTm.subst, CTm.subst_wk, MSubst.liftC_val, _root_.SSA.Ref.Tm.subst_lift_z] at h ⊢
    exact .arrEta hc h (ih' Δ ζ σ)
  | stoupBetaLab hc _ _ ih ih' =>
    intro Δ ζ σ
    have h' := ih' Δ ζ σ
    simp only [CTm.ssubst_subst] at h' ⊢
    exact .stoupBetaLab hc (ih Δ ζ σ) h'
  | arrBeta hc _ _ ih ih' =>
    intro Δ ζ σ
    have h' := ih' Δ ζ σ
    simp only [CTm.subst_subst₁] at h' ⊢
    exact .arrBeta hc (ih Δ ζ σ) h'
  | letBeta hc _ _ ih ih' =>
    intro Δ ζ σ
    have h' := ih' Δ ζ σ
    simp only [CTm.subst_subst₁] at h' ⊢
    exact .letBeta hc (ih Δ ζ σ) h'
  | prodBeta hc _ _ ih ih' =>
    intro Δ ζ σ
    have h' := ih' Δ ζ σ
    simp only [CTm.subst_subst₂] at h' ⊢
    exact .prodBeta hc (ih Δ ζ σ) h'
  | prodEta hc _ _ ih ih' =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    have h' := ih' Δ ζ σ
    simp only [CTm.subst, CTm.subst_pair, CTm.subst_subst₁] at h h' ⊢
    exact .prodEta hc h h'
  | sumBetaL hc _ _ ih ih' =>
    intro Δ ζ σ
    have h' := ih' Δ ζ σ
    simp only [CTm.subst_subst₁] at h' ⊢
    exact .sumBetaL hc (ih Δ ζ σ) h'
  | sumBetaR hc _ _ ih ih' =>
    intro Δ ζ σ
    have h' := ih' Δ ζ σ
    simp only [CTm.subst_subst₁] at h' ⊢
    exact .sumBetaR hc (ih Δ ζ σ) h'
  | sumEta hc _ _ ih ih' =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    have h' := ih' Δ ζ σ
    have el : ∀ {A B : S.Ty}, Tm.subst σ.val.lift
        (Tm.inl (.var .z) : Tm S .pure (A :: _) (.sum A B)) = .inl (.var .z) :=
      fun {_ _} => congrArg Tm.inl (_root_.SSA.Ref.Tm.subst_lift_z σ.val)
    have er : ∀ {A B : S.Ty}, Tm.subst σ.val.lift
        (Tm.inr (.var .z) : Tm S .pure (B :: _) (.sum A B)) = .inr (.var .z) :=
      fun {_ _} => congrArg Tm.inr (_root_.SSA.Ref.Tm.subst_lift_z σ.val)
    simp only [CTm.subst, CTm.subst_substTop, CTm.subst_subst₁, el, er] at h h' ⊢
    exact .sumEta hc h h'
  | stoupBetaReg hc _ _ ih ih' =>
    intro Δ ζ σ
    have h' := ih' Δ ζ σ
    simp only [CTm.ssubst_subst] at h' ⊢
    exact .stoupBetaReg hc (ih Δ ζ σ) h'
  | zeroEta hc u _ _ ih ih' => intro Δ ζ σ; exact .zeroEta hc (u.subst σ.all) (ih Δ ζ σ) (ih' Δ ζ σ)
  | rewrite hc r hvw _ _ ih ih' =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    have h' := ih' Δ ζ σ
    simp only [CTm.subst_subst₁] at h h' ⊢
    refine .rewrite hc (r.subst σ.liftC) (fun δ hne => ?_) h h'
    rw [Tm.lg_subst, Tm.lg_subst, I.val_subst, I.val_subst]
    rw [← T.substEnv_eq σ.all δ]
    exact hvw _ hne
  | fixBeta hc _ _ ih ih' =>
    intro Δ ζ σ
    have h' := ih' Δ ζ σ
    simp only [CTm.ssubst_subst] at h' ⊢
    exact .fixBeta hc (ih Δ ζ σ) h'
  | fixNat hc _ _ ih ih' =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    have h' := ih' Δ ζ σ
    simp only [CTm.subst, CTm.ssubst_subst] at h h' ⊢
    exact .fixNat hc h h'
  | fixDiag hc _ _ ih ih' =>
    intro Δ ζ σ
    have h' := ih' Δ ζ σ
    simp only [CTm.subst, CTm.ssubst_subst] at h' ⊢
    exact .fixDiag hc (ih Δ ζ σ) h'
  | fixUnif hc hp _ _ _ _ _ ihs iht iht' ihh ih =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    simp only [CTm.subst, CTm.ssubst_subst] at h ⊢
    exact .fixUnif hc (hp.subst σ) (ihs Δ ζ σ) (iht Δ ζ σ) (iht' Δ ζ σ) (ihh Δ ζ σ) h
  | fixUnifN hc hp hk _ _ _ _ _ ihs iht iht' ihh ih =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    simp only [CTm.subst, CTm.ssubst_subst] at h ⊢
    exact .fixUnifN hc (hp.subst σ) (hk.subst σ) (ihs Δ ζ σ) (iht Δ ζ σ) (iht' Δ ζ σ) (ihh Δ ζ σ) h
  | det hc _ hnb _ hdet hnb' _ ih ih' ihe =>
    intro Δ ζ σ
    have h := ihe Δ ζ σ
    rw [CTm.choice_subst] at h
    exact .det hc (ih Δ ζ σ) ((𝓔.pred_subst _ σ.all _).2 hnb) (ih' Δ ζ σ)
        ((𝓔.pred_subst _ σ.all _).2 hdet)
      ((𝓔.pred_subst _ σ.all _).2 hnb') h
  | fixUnique hc ρ hρ hwf _ _ _ ihs iht ih =>
    intro Δ ζ σ
    have ht := iht _ _ σ.liftG
    have h := ih Δ ζ σ
    simp only [csubst, CTm.subst_wkG, CTm.ssubst_subst] at ht h ⊢
    exact .fixUnique hc ρ hρ hwf (ihs Δ ζ σ) ht h
  | congObserve hc e hf ho _ ih =>
    intro Δ ζ σ
    have h := ih _ _ σ.liftG
    simp only [csubst] at h ⊢
    exact .congObserve hc (e.subst σ.all) (fun δ hne => by
      rw [RTm.fam_substS]
      exact hf _ (CAssn.nonempty_of_substS σ.all (by simp only [csubst]) hne)) (fun δ hne => by
      rw [RTm.fam_substS]
      exact ho _ (CAssn.nonempty_of_substS σ.all (by simp only [csubst]) hne)) h
  | ghostAssnObserve hc r hPP' _ ih =>
    intro Δ ζ σ; exact .ghostAssnObserve hc (r.subst σ.liftG) (fun δ => hPP' _) (ih Δ ζ σ)
  | congFork hc hΦ hent hP _ _ ih ih' =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    have h' := ih' _ _ σ.liftC
    simp only [csubst] at h h' ⊢
    exact .congFork hc (hΦ.substS σ.all)
      (CAssn.entails_of_substS σ.all (by simp only [csubst]) hent)
      (fun δ hne => hP _ (CAssn.nonempty_of_substS σ.all (by simp only [csubst]) hne)) h h'
  | congJoin hc _ ih =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    simp only [csubst] at h ⊢
    exact .congJoin hc h
  | congDetach hc he _ ih =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    simp only [csubst] at h ⊢
    exact .congDetach hc (fun δ => he _) h
  | congNewlock hc hR _ ih =>
    intro Δ ζ σ
    have h := ih _ _ σ.liftC
    simp only [csubst] at h ⊢
    exact .congNewlock hc
      (fun δ hne => hR _ (CAssn.nonempty_of_substS σ.all (by simp only [csubst]) hne)) h
  | congAcquire hc _ ih =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    simp only [csubst] at h ⊢
    exact .congAcquire hc h
  | congRelease hc _ ih =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    simp only [csubst] at h ⊢
    exact .congRelease hc h
  | congDestroy hc _ ih =>
    intro Δ ζ σ
    have h := ih Δ ζ σ
    simp only [csubst] at h ⊢
    exact .congDestroy hc h
  | law hc hl _ _ _ ihT ih ih' =>
    intro Δ ζ σ
    refine .law hc (hlaw _ hc σ hl) (fun j' hj' => ?_) (ih Δ ζ σ) (ih' Δ ζ σ)
    obtain ⟨τ, hj⟩ := hj'
    exact (ihT _ hj).proof_apply τ

theorem CDerOn.proof_subst {R : Bool → CRule → Prop} (hq : R false .conseq)
    (hq' : ∀ b, R b .congOpFresh → R b .eqConseq)
    (hlaw : ∀ b, R b .law → Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : CDerOn 𝒪 𝓔 Ax R (j.subst σ) :=
  (h.proof_substOK hq hq' hlaw).proof_apply σ

theorem CDer.proof_subst (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) {j : CJudg T 𝓔} (h : CDer 𝒪 𝓔 Ax j)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : CDer 𝒪 𝓔 Ax (j.subst σ) :=
  (h.toOn.proof_subst trivial (fun _ _ => trivial) (fun _ _ => hlaw) σ).toCDer

end Ref

end SSA.V029ee33c
