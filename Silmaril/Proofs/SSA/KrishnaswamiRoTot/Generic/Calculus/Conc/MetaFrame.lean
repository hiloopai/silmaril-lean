module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaFrame.Defs

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaFrame.lean`
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S} {ξ : Comp Γ}

theorem CJudg.FrameOK.proof_apply {R : Bool → CRule → Prop} {j : CJudg T 𝓔} (h : CJudg.FrameOK 𝒪 Ax R j)
    (F : CAssn T j.ctx) : CDerOn 𝒪 𝓔 Ax R (j.star F) := by
  cases j <;> exact h F

local macro "ok " h:ident : term =>
  `((⟨$h, by decide, by decide, by decide, by decide⟩ : CRule.NoFrame _ _ _))

theorem CDerOn.proof_frameOK {R : Bool → CRule → Prop} {j : CJudg T 𝓔}
    (hlaw : ∀ b, R b .law → Vff77e904.Ref.CLaw.FrameClosed 𝓔 Ax) (hW : ∀ b, R b .fixUnifN → NomSepAlg.W1 𝔸 W)
    (h : CDerOn 𝒪 𝓔 Ax R j) : CJudg.FrameOK 𝒪 Ax (CRule.NoFrame R) j := by
  induction h with
  | stoup hc μ => intro F; exact .stoup (ok hc) μ
  | fst hc μ _ ih => intro F; exact .fst (ok hc) μ (ih F)
  | snd hc μ _ ih => intro F; exact .snd (ok hc) μ (ih F)
  | pair hc μ _ _ ih ih' => intro F; exact .pair (ok hc) μ (ih F) (ih' F)
  | top hc μ => intro F; exact .top (ok hc) μ
  | lam hc μ _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star] at h
    exact .lam (ok hc) μ h
  | fix hc _ _ ih ih' => intro F; exact .fix (ok hc) (ih F) (ih' F)
  | fixTotal hc ρ hρ hwf _ _ ih ih' =>
    intro F
    have h := ih' F.wk
    simp only [LTyR.star_prod, ← LTyR.wk_star, LTyR.lower_star_wk] at h
    rw [LTyR.ex_star]
    exact .fixTotal (ok hc) ρ hρ hwf (ih F) h
  | forgetLab hc _ ih => intro F; exact .forgetLab (ok hc) (ih F)
  | sletLab hc μ _ _ ih ih' => intro F; exact .sletLab (ok hc) μ (ih F) (ih' F)
  | subLab hc μ _ hM ih => intro F; exact .subLab (ok hc) μ (ih F) (hM.star F)
  | narrowLab hc μ _ hL ih => intro F; exact .narrowLab (ok hc) μ (ih F) (hL.star F)
  | meet hc μ _ _ ih ih' =>
    intro F
    rw [LTyR.meet_star]
    exact .meet (ok hc) μ (ih F) (ih' F)
  | frameLab _ μ _ F₀ ih =>
    intro F
    rw [LTyR.star_assoc, LTyR.star_assoc]
    exact ih (F₀.star F)
  | exLab hc μ _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star] at h
    rw [LTyR.ex_star]
    exact .exLab (ok hc) μ h
  | app hc μ _ v hφ ih => intro F; exact .app (ok hc) μ (ih F) v hφ
  | let_ hc μ _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_eqTop _)] at h
    exact .let_ (ok hc) μ h
  | letpair hc μ _ ih =>
    intro F
    have h := ih F.wk.wk
    rw [← LTyR.wk_star, ← LTyR.wk_star, ← Assn.pure_wk₂_eq (Assn.isPure_pairTop _)] at h
    exact .letpair (ok hc) μ h
  | case hc μ _ _ ih ih' =>
    intro F
    have h := ih F.wk
    have h' := ih' F.wk
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inlTop _)] at h
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inrTop _)] at h'
    exact .case (ok hc) μ h h'
  | abort hc μ v => intro F; exact .abort (ok hc) μ v
  | sletReg hc μ _ _ ih ih' => intro F; exact .sletReg (ok hc) μ (ih F) (ih' F)
  | conseq hc μ _ hP ih => intro F; exact .conseq (ok hc) μ (ih F) (Assn.star_mono_left hP F)
  | narrowReg hc μ _ hL ih => intro F; exact .narrowReg (ok hc) μ (ih F) (hL.star F)
  | or hc μ _ _ ih ih' =>
    intro F
    rw [Assn.or_star_eq]
    exact .or (ok hc) μ (ih F) (ih' F)
  | bot hc μ =>
    intro F
    rw [Assn.bot_star_eq]
    exact .bot (ok hc) μ
  | frameReg _ μ _ F₀ ih =>
    intro F
    rw [LTyR.star_assoc, Designated.Ref.star_assoc _ F₀ F]
    exact ih (F₀.star F)
  | exReg hc μ _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star] at h
    rw [Designated.Ref.ex_star]
    exact .exReg (ok hc) μ h
  | forgetReg hc _ ih => intro F; exact .forgetReg (ok hc) (ih F)
  | @op hc μ _ _ _ _ _ a v e F₀ F' _ _ hside hex _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, Designated.Ref.star_assoc] at h
    rw [Designated.Ref.star_assoc _ F₀ F]
    exact .op (ok hc) μ a v e hside (hex.frame F) h
  | @opFresh hc μ _ _ _ _ _ a v e F₀ F' _ _ hf hside hex _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.and_pure_star_eq Assn.isPure_fresh, Designated.Ref.star_assoc] at h
    rw [Designated.Ref.star_assoc _ F₀ F]
    exact .opFresh (ok hc) μ a v e hf hside (hex.frame F) h
  | @observe hc μ _ _ _ _ _ _ F₀ _ _ e hf ho _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.pure_assoc_wk'_eq (Assn.isPure_eqTop _)] at h
    rw [Designated.Ref.star_assoc _ F₀ F]
    exact .observe (ok hc) μ e (fun γ hne => hf γ (Assn.nonempty_of_star_frame hne))
      (fun γ hne => ho γ (Assn.nonempty_of_star_frame hne)) h
  | @fork hc _ _ _ _ _ _ F₀ _ _ _ _ _ _ hΦ hent hP _ _ ihc ih =>
    intro F
    have hc' := ihc Assn.emp
    rw [LTyR.star_emp, Designated.Ref.star_emp] at hc'
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at h
    rw [Designated.Ref.star_assoc _ F₀ F]
    exact .fork (ok hc) hΦ (hΦ.of_star_frame hent)
      (fun γ hne => hP γ (Assn.nonempty_of_star_frame hne)) hc' h
  | @forkTotal hc _ _ _ _ _ _ F₀ _ _ _ _ _ _ hΦ hent hP hH _ _ ihc ih =>
    intro F
    have hc' := ihc Assn.emp
    rw [LTyR.star_emp, Designated.Ref.star_emp] at hc'
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at h
    rw [Designated.Ref.star_assoc _ F₀ F]
    exact .forkTotal (ok hc) hΦ (hΦ.of_star_frame hent)
      (fun γ hne => hP γ (Assn.nonempty_of_star_frame hne))
      (fun γ hne => hH γ (Assn.nonempty_of_star_frame hne)) hc' h
  | @join hc _ _ _ _ _ F₀ _ _ _ _ ih =>
    intro F
    have h := ih F
    rw [Designated.Ref.star_assoc _ F₀ F] at h ⊢
    exact .join (ok hc) h
  | @joinTotal hc _ _ _ _ _ F₀ _ _ _ _ _ hb _ ih =>
    intro F
    have h := ih F
    rw [Designated.Ref.star_assoc _ F₀ F] at h ⊢
    exact .joinTotal (ok hc) hb h
  | @detach hc μ _ _ _ _ _ F₀ _ _ _ he _ ih =>
    intro F
    rw [Designated.Ref.star_assoc _ F₀ F]
    exact .detach (ok hc) μ he (ih F)
  | @newlock hc μ _ _ _ _ _ F₀ _ _ hR' hH _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at h
    rw [Designated.Ref.star_assoc _ F₀ F]
    exact .newlock (ok hc) μ (fun γ hne => hR' γ (Assn.nonempty_of_star_frame hne))
      (fun hμ γ hne => hH hμ γ (Assn.nonempty_of_star_frame hne)) h
  | @acquire hc μ _ _ _ _ _ F₀ _ _ _ _ _ _ _ _ hb _ ih =>
    intro F
    have h := ih F
    rw [Designated.Ref.star_assoc _ F₀ F] at h ⊢
    exact .acquire (ok hc) μ hb h
  | @acquire1 hc μ _ _ _ _ _ F₀ _ _ _ _ _ hb _ ih =>
    intro F
    have h := ih F
    rw [Designated.Ref.star_assoc _ F₀ F] at h ⊢
    exact .acquire1 (ok hc) μ hb h
  | @release hc μ _ _ _ _ _ F₀ _ _ _ _ _ _ _ _ hH _ ih =>
    intro F
    have h := ih F
    rw [Designated.Ref.star_assoc _ F₀ F] at h ⊢
    exact .release (ok hc) μ hH h
  | @destroy hc μ _ _ _ _ _ F₀ _ _ _ _ ih =>
    intro F
    have h := ih F
    rw [Designated.Ref.star_assoc _ F₀ F] at h ⊢
    exact .destroy (ok hc) μ h
  | subEffectReg hc μ _ hle ih =>
    intro F
    exact .subEffectReg (ok hc) μ (ih F) (𝓔.le_frame F hle)
  | thenReg hc μ _ δ ih =>
    intro F
    rw [LTyR.seq_star]
    exact .thenReg (ok hc) μ (ih F) δ
  | thenLab hc μ _ δ ih =>
    intro F
    rw [LTyR.seq_star, LTyR.seq_star]
    exact .thenLab (ok hc) μ (ih F) δ
  | roInv hc _ hro F' F₀ hlf δ ih =>
    intro F
    have h := ih Assn.emp
    rw [LTyR.star_emp, Designated.Ref.star_emp] at h
    rw [LTyR.seq_star, LTyR.star_assoc, Designated.Ref.star_assoc _ F₀ F]
    exact .roInv (ok hc) h hro F' (F₀.star F) hlf δ
  | roInvTot hc _ hro hlf F' F₀ δ ih =>
    intro F
    have h := ih Assn.emp
    rw [LTyR.star_emp, Designated.Ref.star_emp] at h
    rw [LTyR.seq_star, LTyR.star_assoc, Designated.Ref.star_assoc _ F₀ F]
    exact .roInvTot (ok hc) h hro hlf F' (F₀.star F) δ

  | eqEffectReg hc μ _ _ _ ih ihe ih' =>
    intro F; exact .eqEffectReg (ok hc) μ (ih F) (ihe F) (ih' F)
  | eqEffectLab hc μ _ hM _ _ ih ihe ih' =>
    intro F; exact .eqEffectLab (ok hc) μ (ih F) (LTyR.star_set_eq hM F) (ihe F) (ih' F)
  | reflReg hc _ ih => intro F; exact .reflReg (ok hc) (ih F)
  | symmReg hc _ ih => intro F; exact .symmReg (ok hc) (ih F)
  | transReg hc _ _ ih ih' => intro F; exact .transReg (ok hc) (ih F) (ih' F)
  | eqConseq hc _ hP ih => intro F; exact .eqConseq (ok hc) (ih F) (Assn.star_mono_left hP F)
  | eqNarrowReg hc _ hL ih => intro F; exact .eqNarrowReg (ok hc) (ih F) (hL.star F)
  | eqOr hc _ _ ih ih' =>
    intro F
    rw [Assn.or_star_eq]
    exact .eqOr (ok hc) (ih F) (ih' F)
  | eqEx hc _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star] at h
    rw [Designated.Ref.ex_star]
    exact .eqEx (ok hc) h
  | eqBot hc =>
    intro F
    rw [Assn.bot_star_eq]
    exact .eqBot (ok hc)
  | eqFrameReg _ _ F₀ ih =>
    intro F
    rw [LTyR.star_assoc, Designated.Ref.star_assoc _ F₀ F]
    exact ih (F₀.star F)
  | effReg hc _ hL ih => intro F; exact .effReg (ok hc) (ih F) (LTyR.star_set_eq hL F)
  | reflLab hc _ ih => intro F; exact .reflLab (ok hc) (ih F)
  | symmLab hc _ ih => intro F; exact .symmLab (ok hc) (ih F)
  | transLab hc _ _ ih ih' => intro F; exact .transLab (ok hc) (ih F) (ih' F)
  | eqSubLab hc _ hM ih => intro F; exact .eqSubLab (ok hc) (ih F) (hM.star F)
  | eqNarrowLab hc _ hL ih => intro F; exact .eqNarrowLab (ok hc) (ih F) (hL.star F)
  | eqFrameLab _ _ F₀ ih =>
    intro F
    rw [LTyR.star_assoc, LTyR.star_assoc]
    exact ih (F₀.star F)
  | effLab hc _ hL hM ih =>
    intro F
    exact .effLab (ok hc) (ih F) (LTyR.star_set_eq hL F) (LTyR.star_set_eq hM F)
  | eqMeet hc _ _ ih ih' =>
    intro F
    rw [LTyR.meet_star]
    exact .eqMeet (ok hc) (ih F) (ih' F)
  | eqExLab hc _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star] at h
    rw [LTyR.ex_star]
    exact .eqExLab (ok hc) h
  | congFst hc _ ih => intro F; exact .congFst (ok hc) (ih F)
  | congSnd hc _ ih => intro F; exact .congSnd (ok hc) (ih F)
  | congPair hc _ _ ih ih' => intro F; exact .congPair (ok hc) (ih F) (ih' F)
  | congLam hc φ _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star] at h
    exact .congLam (ok hc) φ h
  | congFix hc _ _ ih ih' => intro F; exact .congFix (ok hc) (ih F) (ih' F)
  | congSletLab hc _ _ ih ih' => intro F; exact .congSletLab (ok hc) (ih F) (ih' F)
  | congApp hc _ v ih => intro F; exact .congApp (ok hc) (ih F) v
  | congLet hc _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_eqTop _)] at h
    exact .congLet (ok hc) h
  | congLetpair hc _ ih =>
    intro F
    have h := ih F.wk.wk
    rw [← LTyR.wk_star, ← LTyR.wk_star, ← Assn.pure_wk₂_eq (Assn.isPure_pairTop _)] at h
    exact .congLetpair (ok hc) h
  | @congOp _ hc _ _ _ _ _ a v e F₀ F' _ _ hside hex _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, Designated.Ref.star_assoc] at h
    rw [Designated.Ref.star_assoc _ F₀ F]
    exact .congOp (ok hc) a v e hside (hex.frame F) h
  | @congOpFresh _ hc _ _ _ _ _ a v e F₀ F' _ _ hf hside hex _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.and_pure_star_eq Assn.isPure_fresh, Designated.Ref.star_assoc] at h
    rw [Designated.Ref.star_assoc _ F₀ F]
    exact .congOpFresh (ok hc) a v e hf hside (hex.frame F) h
  | congCase hc _ _ ih ih' =>
    intro F
    have h := ih F.wk
    have h' := ih' F.wk
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inlTop _)] at h
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inrTop _)] at h'
    exact .congCase (ok hc) h h'
  | congSletReg hc _ _ ih ih' => intro F; exact .congSletReg (ok hc) (ih F) (ih' F)
  | andBeta1 hc _ _ ih ih' => intro F; exact .andBeta1 (ok hc) (ih F) (ih' F)
  | andBeta2 hc _ _ ih ih' => intro F; exact .andBeta2 (ok hc) (ih F) (ih' F)
  | andEta hc _ _ ih ih' => intro F; exact .andEta (ok hc) (ih F) (ih' F)
  | topEta hc _ _ ih ih' => intro F; exact .topEta (ok hc) (ih F) (ih' F)
  | arrEta hc _ _ ih ih' => intro F; exact .arrEta (ok hc) (ih F) (ih' F)
  | stoupBetaLab hc _ _ ih ih' => intro F; exact .stoupBetaLab (ok hc) (ih F) (ih' F)
  | arrBeta hc _ _ ih ih' => intro F; exact .arrBeta (ok hc) (ih F) (ih' F)
  | letBeta hc _ _ ih ih' => intro F; exact .letBeta (ok hc) (ih F) (ih' F)
  | prodBeta hc _ _ ih ih' => intro F; exact .prodBeta (ok hc) (ih F) (ih' F)
  | prodEta hc _ _ ih ih' => intro F; exact .prodEta (ok hc) (ih F) (ih' F)
  | sumBetaL hc _ _ ih ih' => intro F; exact .sumBetaL (ok hc) (ih F) (ih' F)
  | sumBetaR hc _ _ ih ih' => intro F; exact .sumBetaR (ok hc) (ih F) (ih' F)
  | sumEta hc _ _ ih ih' => intro F; exact .sumEta (ok hc) (ih F) (ih' F)
  | stoupBetaReg hc _ _ ih ih' => intro F; exact .stoupBetaReg (ok hc) (ih F) (ih' F)
  | zeroEta hc u _ _ ih ih' => intro F; exact .zeroEta (ok hc) u (ih F) (ih' F)
  | rewrite hc r hvw _ _ ih ih' =>
    intro F
    exact .rewrite (ok hc) r (fun γ hne => hvw γ (Assn.nonempty_of_star hne)) (ih F) (ih' F)
  | fixBeta hc _ _ ih ih' => intro F; exact .fixBeta (ok hc) (ih F) (ih' F)
  | fixNat hc _ _ ih ih' => intro F; exact .fixNat (ok hc) (ih F) (ih' F)
  | fixDiag hc _ _ ih ih' => intro F; exact .fixDiag (ok hc) (ih F) (ih' F)
  | fixUnique hc ρ hρ hwf _ _ _ ihs iht ih =>
    intro F
    have ht := iht F.wk
    simp only [LTyR.star_prod, ← LTyR.wk_star, LTyR.lower_star_wk] at ht
    have h := ih F
    rw [LTyR.ex_star] at h ⊢
    exact .fixUnique (ok hc) ρ hρ hwf (ihs F) ht h
  | fixUnif hc hp _ _ _ _ _ ihs iht iht' ihh ih =>
    intro F
    exact .fixUnif (ok hc) hp (ihs F) (iht F) (iht' F) (ihh F) (ih F)
  | fixUnifN hc hp hk _ _ _ _ _ ihs iht iht' ihh ih =>
    intro F
    exact .fixUnifN (ok hc) hp (hk.star (hW _ hc) F) (ihs F) (iht F) (iht' F) (ihh F) (ih F)
  | det hc _ hnb _ hdet hnb' _ ih ih' ihe =>
    intro F
    exact .det (ok hc) (ih F) hnb (ih' F) hdet hnb' (ihe F)
  | @congObserve _ hc _ _ _ _ _ _ F₀ _ _ e hf ho _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.pure_assoc_wk'_eq (Assn.isPure_eqTop _)] at h
    rw [Designated.Ref.star_assoc _ F₀ F]
    exact .congObserve (ok hc) e (fun γ hne => hf γ (Assn.nonempty_of_star_frame hne))
      (fun γ hne => ho γ (Assn.nonempty_of_star_frame hne)) h
  | ghostAssnObserve hc r hPP' _ ih => intro F; exact .ghostAssnObserve (ok hc) r hPP' (ih F)
  | @congFork _ hc _ _ _ _ _ _ F₀ _ _ _ _ _ _ hΦ hent hP _ _ ihc ih =>
    intro F
    have hc' := ihc Assn.emp
    rw [LTyR.star_emp, Designated.Ref.star_emp] at hc'
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at h
    rw [Designated.Ref.star_assoc _ F₀ F]
    exact .congFork (ok hc) hΦ (hΦ.of_star_frame hent)
      (fun γ hne => hP γ (Assn.nonempty_of_star_frame hne)) hc' h
  | @congJoin _ hc _ _ _ _ _ F₀ _ _ _ _ ih =>
    intro F
    have h := ih F
    rw [Designated.Ref.star_assoc _ F₀ F] at h ⊢
    exact .congJoin (ok hc) h
  | @congDetach _ hc _ _ _ _ _ F₀ _ _ _ he _ ih =>
    intro F
    rw [Designated.Ref.star_assoc _ F₀ F]
    exact .congDetach (ok hc) he (ih F)
  | @congNewlock _ hc _ _ _ _ _ F₀ _ _ hR _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at h
    rw [Designated.Ref.star_assoc _ F₀ F]
    exact .congNewlock (ok hc) (fun γ hne => hR γ (Assn.nonempty_of_star_frame hne)) h
  | @congAcquire _ hc _ _ _ _ _ F₀ _ _ _ _ _ _ _ _ _ ih =>
    intro F
    have h := ih F
    rw [Designated.Ref.star_assoc _ F₀ F] at h ⊢
    exact .congAcquire (ok hc) h
  | @congRelease _ hc _ _ _ _ _ F₀ _ _ _ _ _ _ _ _ _ ih =>
    intro F
    have h := ih F
    rw [Designated.Ref.star_assoc _ F₀ F] at h ⊢
    exact .congRelease (ok hc) h
  | @congDestroy _ hc _ _ _ _ _ F₀ _ _ _ _ ih =>
    intro F
    have h := ih F
    rw [Designated.Ref.star_assoc _ F₀ F] at h ⊢
    exact .congDestroy (ok hc) h
  | law hc hl _ _ _ ihT ih ih' =>
    intro F
    refine .law (ok hc) (hlaw _ hc F hl) (fun j' hj' => ?_) (ih F) (ih' F)
    obtain ⟨F', hj⟩ := hj'
    exact (ihT _ hj).proof_apply F'

section Statements

variable {R : Bool → CRule → Prop} (hlaw : ∀ b, R b .law → Vff77e904.Ref.CLaw.FrameClosed 𝓔 Ax)
  (hW : ∀ b, R b .fixUnifN → NomSepAlg.W1 𝔸 W)

include hlaw hW

theorem CDerOn.proof_frame {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) (F : CAssn T j.ctx) :
    CDerOn 𝒪 𝓔 Ax (CRule.NoFrame R) (j.star F) :=
  (h.proof_frameOK hlaw hW).proof_apply F

theorem CDerOn.proof_noFrame {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) :
    CDerOn 𝒪 𝓔 Ax (CRule.NoFrame R) j := by
  have h' := h.proof_frame hlaw hW Assn.emp
  rwa [Vff77e904.Ref.CJudg.star_emp] at h'

omit hlaw hW in
theorem CDerOn.proof_noFrame_typing (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)
    {j : CJudg T 𝓔}
    (h : CDerOn 𝒪 𝓔 Ax R j) (hj : j.IsTy) : CDerOn 𝒪 𝓔 Ax (CRule.NoFrame R) j :=
  ((h.typing hE hE' hj).proof_noFrame (fun _ h => absurd h.2 (by decide))
    fun _ h => absurd h.2 (by decide)).mono
    fun _ _ hc => ⟨hc.1.1, hc.2⟩

end Statements

end Ref

end SSA.V029ee33c
