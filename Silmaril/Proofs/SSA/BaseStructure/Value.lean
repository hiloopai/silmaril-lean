module

public import Silmaril.SSA.BaseStructure.Defs
import Silmaril.Proofs.SSA.BaseStructure.Rules
import Silmaril.Proofs.SSA.BaseStructure.Term
import Silmaril.Proofs.SSA.BaseStructure.NameSubst

/-!
# S2 and S3 on base derivations

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

attribute [local csubst] EffectSubst.wk EffectSubst.fx EffectSubst.act EffectSubst.seq EffectSubst.join
  EffectSubst.one EffectSubst.inhale EffectSubst.exhale EffectSubst.observe EffectSubst.new EffectSubst.par

/-- (S3), in the form of the induction. -/
theorem substOK (g : EffectSubst 𝓔) {R : Rule → Prop} (hq : R .conseq)
    (hq' : R .congNew → R .conseqEq)
    {j : Judg I 𝓔}
    (h : On Sg 𝓔 R j) : SubstOK g Sg R j := by
  induction h with
  | stoup hc => intro Δ σ hg; exact .stoup hc
  | fst hc _ ih => intro Δ σ hg; exact .fst hc (ih Δ σ hg)
  | snd hc _ ih => intro Δ σ hg; exact .snd hc (ih Δ σ hg)
  | pair hc _ _ ih ih' => intro Δ σ hg; exact .pair hc (ih Δ σ hg) (ih' Δ σ hg)
  | top hc => intro Δ σ hg; exact .top hc
  | lam hc _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    simp only [csubst] at h ⊢
    have h' := On.lam hc h
    rwa [g.fx] at h'
  | fix hc _ _ ih ih' => intro Δ σ hg; exact .fix hc (ih Δ σ hg) (ih' Δ σ hg)
  | fixTotal hc ρ hρ hwf _ _ ih ih' =>
    intro Δ σ hg
    have h := ih' _ σ.lift (admissible_lift hg)
    simp only [csubst, subst_wk] at h ⊢
    exact .fixTotal hc ρ hρ hwf (ih Δ σ hg) h
  | forgetLab hc _ ih => intro Δ σ hg; exact .forgetLab hc (ih Δ σ hg)
  | sletLab hc _ _ ih ih' => intro Δ σ hg; exact .sletLab hc (ih Δ σ hg) (ih' Δ σ hg)
  | subLab hc _ hM ih => intro Δ σ hg; exact .subLab hc (ih Δ σ hg) (hM.substS σ)
  | narrowLab hc _ hL ih => intro Δ σ hg; exact .narrowLab hc (ih Δ σ hg) (hL.substS σ)
  | meet hc _ _ ih ih' =>
    intro Δ σ hg
    simp only [csubst]
    exact .meet hc (ih Δ σ hg) (ih' Δ σ hg)
  | frameLab hc _ F ih =>
    intro Δ σ hg
    simp only [csubst]
    exact .frameLab hc (ih Δ σ hg) (F.substS σ)
  | exLab hc _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    simp only [csubst, subst_wk] at h ⊢
    exact .exLab hc h
  | app hc _ v hφ ih =>
    intro Δ σ hg
    have h := ih Δ σ hg
    simp only [csubst] at h ⊢
    exact .app hc h (v.subst σ) (by rw [g.fx]; exact hφ)
  | let_ hc _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    simp only [csubst] at h
    exact .let_ hc h
  | letpair hc _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift.lift (admissible_lift (admissible_lift hg))
    simp only [csubst] at h
    exact .letpair hc h
  | case hc _ _ ih ih' =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    have h' := ih' _ σ.lift (admissible_lift hg)
    simp only [csubst] at h h' ⊢
    exact .case hc h h'
  | abort hc v =>
    intro Δ σ hg
    simp only [csubst]
    exact .abort hc (v.subst σ)
  | sletReg hc _ _ ih ih' => intro Δ σ hg; exact .sletReg hc (ih Δ σ hg) (ih' Δ σ hg)
  | conseq hc _ hP ih => intro Δ σ hg; exact .conseq hc (ih Δ σ hg) (hP.substS σ)
  | narrowReg hc _ hL ih => intro Δ σ hg; exact .narrowReg hc (ih Δ σ hg) (hL.substS σ)
  | or hc _ _ ih ih' => intro Δ σ hg; exact .or hc (ih Δ σ hg) (ih' Δ σ hg)
  | bot hc =>
    intro Δ σ hg
    simp only [csubst]
    exact .bot hc
  | frameReg hc _ F ih =>
    intro Δ σ hg
    simp only [csubst]
    exact .frameReg hc (ih Δ σ hg) (F.substS σ)
  | exReg hc _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    simp only [csubst, subst_wk] at h ⊢
    exact .exReg hc h
  | forgetReg hc _ ih => intro Δ σ hg; exact .forgetReg hc (ih Δ σ hg)
  | op hc v e _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    simp only [csubst] at h ⊢
    exact .op hc (v.subst σ) (e.subst σ) h
  | opFresh hc v e hf _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    simp only [csubst] at h ⊢
    exact .opFresh hc (v.subst σ) (e.subst σ) hf (.conseq hq h (Assn.and_fresh_substS _ σ))
  | inhale hc _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    simp only [csubst] at h ⊢
    exact .inhale hc h
  | inhaleTotal hc hav _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    simp only [csubst] at h ⊢
    exact .inhaleTotal hc (hav.substS σ) h
  | exhale hc e hd _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    simp only [csubst] at h ⊢
    exact .exhale hc (e.subst σ) (fun δ => by rw [RTm.fam_substS]; exact hd _) h
  | observe hc e hf _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    simp only [csubst] at h ⊢
    exact .observe hc (e.subst σ) (fun δ => by rw [RTm.fam_substS]; exact hf _) h
  | new hc _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    simp only [csubst] at h ⊢
    exact .new hc (.conseq hq h (Assn.and_fresh_substS _ σ))
  | subEffectReg hc _ hle ih => intro Δ σ hg; exact .subEffectReg hc (ih Δ σ hg) (g.le_subst σ hle)
  | thenReg hc _ δ ih =>
    intro Δ σ hg
    have h := On.thenReg hc (ih Δ σ hg) (g.map σ δ)
    simp only [csubst] at h ⊢
    exact h
  | thenLab hc _ δ ih =>
    intro Δ σ hg
    have h := On.thenLab hc (ih Δ σ hg) δ
    simp only [csubst] at h ⊢
    exact h
  | roInv hc _ hro F' F δ ih =>
    intro Δ σ hg
    have h := On.roInv hc (ih Δ σ hg) ((map_pred g .ro σ _).2 hro) (F'.substS σ) (F.substS σ)
      (g.map σ δ)
    simp only [csubst] at h ⊢
    exact h

  | eqEffectReg hc _ _ _ ih ihe ih' =>
    intro Δ σ hg; exact .eqEffectReg hc (ih Δ σ hg) (ihe Δ σ hg) (ih' Δ σ hg)
  | eqEffectLab hc _ hM _ _ ih ihe ih' =>
    intro Δ σ hg
    exact .eqEffectLab hc (ih Δ σ hg) (subst_set_eq hM σ) (ihe Δ σ hg) (ih' Δ σ hg)
  | reflReg hc _ ih => intro Δ σ hg; exact .reflReg hc (ih Δ σ hg)
  | symmReg hc _ ih => intro Δ σ hg; exact .symmReg hc (ih Δ σ hg)
  | transReg hc _ _ ih ih' => intro Δ σ hg; exact .transReg hc (ih Δ σ hg) (ih' Δ σ hg)
  | conseqEq hc _ hP ih => intro Δ σ hg; exact .conseqEq hc (ih Δ σ hg) (hP.substS σ)
  | narrowEq hc _ hL ih => intro Δ σ hg; exact .narrowEq hc (ih Δ σ hg) (hL.substS σ)
  | orEq hc _ _ ih ih' => intro Δ σ hg; exact .orEq hc (ih Δ σ hg) (ih' Δ σ hg)
  | exEq hc _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    simp only [csubst, subst_wk] at h ⊢
    exact .exEq hc h
  | botEq hc r s =>
    intro Δ σ hg
    simp only [csubst]
    exact .botEq hc (r.subst σ) (s.subst σ)
  | frameEq hc _ F ih =>
    intro Δ σ hg
    simp only [csubst]
    exact .frameEq hc (ih Δ σ hg) (F.substS σ)
  | effEq hc _ hL ih => intro Δ σ hg; exact .effEq hc (ih Δ σ hg) (subst_set_eq hL σ)
  | reflLab hc _ ih => intro Δ σ hg; exact .reflLab hc (ih Δ σ hg)
  | symmLab hc _ ih => intro Δ σ hg; exact .symmLab hc (ih Δ σ hg)
  | transLab hc _ _ ih ih' => intro Δ σ hg; exact .transLab hc (ih Δ σ hg) (ih' Δ σ hg)
  | subEq hc _ hM ih => intro Δ σ hg; exact .subEq hc (ih Δ σ hg) (hM.substS σ)
  | narrowEqLab hc _ hL ih => intro Δ σ hg; exact .narrowEqLab hc (ih Δ σ hg) (hL.substS σ)
  | frameEqLab hc _ F ih =>
    intro Δ σ hg
    simp only [csubst]
    exact .frameEqLab hc (ih Δ σ hg) (F.substS σ)
  | effEqLab hc _ hL hM ih =>
    intro Δ σ hg
    exact .effEqLab hc (ih Δ σ hg) (subst_set_eq hL σ) (subst_set_eq hM σ)
  | congFst hc _ ih => intro Δ σ hg; exact .congFst hc (ih Δ σ hg)
  | congSnd hc _ ih => intro Δ σ hg; exact .congSnd hc (ih Δ σ hg)
  | congPair hc _ _ ih ih' => intro Δ σ hg; exact .congPair hc (ih Δ σ hg) (ih' Δ σ hg)
  | congLam hc _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    simp only [csubst] at h ⊢
    exact .congLam hc h
  | congFix hc _ _ ih ih' => intro Δ σ hg; exact .congFix hc (ih Δ σ hg) (ih' Δ σ hg)
  | congSletLab hc _ _ ih ih' => intro Δ σ hg; exact .congSletLab hc (ih Δ σ hg) (ih' Δ σ hg)
  | congApp hc _ v ih =>
    intro Δ σ hg
    have h := ih Δ σ hg
    simp only [csubst] at h ⊢
    exact .congApp hc h (subst_valEq v σ)
  | congLet hc hv _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    simp only [csubst] at h
    exact .congLet hc (subst_valEq hv σ) h
  | congLetpair hc hv _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift.lift (admissible_lift (admissible_lift hg))
    simp only [csubst] at h
    exact .congLetpair hc (subst_valEq hv σ) h
  | congOp hc e hv _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    simp only [csubst] at h ⊢
    exact .congOp hc (e.subst σ) (subst_valEq hv σ) h
  | congCase hc hv _ _ ih ih' =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    have h' := ih' _ σ.lift (admissible_lift hg)
    simp only [csubst] at h h' ⊢
    exact .congCase hc (subst_valEq hv σ) h h'
  | congSletReg hc _ _ ih ih' => intro Δ σ hg; exact .congSletReg hc (ih Δ σ hg) (ih' Δ σ hg)
  | andBeta1 hc _ _ ih ih' => intro Δ σ hg; exact .andBeta1 hc (ih Δ σ hg) (ih' Δ σ hg)
  | andBeta2 hc _ _ ih ih' => intro Δ σ hg; exact .andBeta2 hc (ih Δ σ hg) (ih' Δ σ hg)
  | andEta hc _ _ ih ih' => intro Δ σ hg; exact .andEta hc (ih Δ σ hg) (ih' Δ σ hg)
  | topEta hc _ _ ih ih' => intro Δ σ hg; exact .topEta hc (ih Δ σ hg) (ih' Δ σ hg)
  | arrEta hc _ _ ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    simp only [RTm.subst, subst_wk, Tm.subst_lift_z] at h ⊢
    exact .arrEta hc h (ih' Δ σ hg)
  | stoupBetaLab hc _ _ ih ih' =>
    intro Δ σ hg
    have h' := ih' Δ σ hg
    simp only [ssubst_subst] at h' ⊢
    exact .stoupBetaLab hc (ih Δ σ hg) h'
  | arrBeta hc _ _ ih ih' =>
    intro Δ σ hg
    have h' := ih' Δ σ hg
    simp only [subst_subst₁] at h' ⊢
    exact .arrBeta hc (ih Δ σ hg) h'
  | letBeta hc _ _ ih ih' =>
    intro Δ σ hg
    have h' := ih' Δ σ hg
    simp only [subst_subst₁] at h' ⊢
    exact .letBeta hc (ih Δ σ hg) h'
  | prodBeta hc _ _ ih ih' =>
    intro Δ σ hg
    have h' := ih' Δ σ hg
    simp only [subst_subst₂] at h' ⊢
    exact .prodBeta hc (ih Δ σ hg) h'
  | prodEta hc _ _ ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    simp only [RTm.subst, subst_pair, subst_subst₁] at h h' ⊢
    exact .prodEta hc h h'
  | sumBetaL hc _ _ ih ih' =>
    intro Δ σ hg
    have h' := ih' Δ σ hg
    simp only [subst_subst₁] at h' ⊢
    exact .sumBetaL hc (ih Δ σ hg) h'
  | sumBetaR hc _ _ ih ih' =>
    intro Δ σ hg
    have h' := ih' Δ σ hg
    simp only [subst_subst₁] at h' ⊢
    exact .sumBetaR hc (ih Δ σ hg) h'
  | sumEta hc _ _ ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    have el : ∀ {A B : S.Ty}, Tm.subst σ.lift
        (Tm.inl (.var .z) : Tm S .pure (A :: _) (.sum A B)) = .inl (.var .z) :=
      fun {_ _} => congrArg Tm.inl (Tm.subst_lift_z σ)
    have er : ∀ {A B : S.Ty}, Tm.subst σ.lift
        (Tm.inr (.var .z) : Tm S .pure (B :: _) (.sum A B)) = .inr (.var .z) :=
      fun {_ _} => congrArg Tm.inr (Tm.subst_lift_z σ)
    simp only [RTm.subst, subst_substTop, subst_subst₁, el, er] at h h' ⊢
    exact .sumEta hc h h'
  | stoupBetaReg hc _ _ ih ih' =>
    intro Δ σ hg
    have h' := ih' Δ σ hg
    simp only [ssubst_subst] at h' ⊢
    exact .stoupBetaReg hc (ih Δ σ hg) h'
  | zeroEta hc u _ _ ih ih' => intro Δ σ hg; exact .zeroEta hc (u.subst σ) (ih Δ σ hg) (ih' Δ σ hg)
  | rewrite hc r hvw _ _ ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    simp only [subst_subst₁] at h h' ⊢
    exact .rewrite hc (r.subst σ.lift)
      (fun δ hne => by
        rw [I.val_subst, I.val_subst]
        exact hvw _ hne) h h'
  | fixBeta hc _ _ ih ih' =>
    intro Δ σ hg
    have h' := ih' Δ σ hg
    simp only [ssubst_subst] at h' ⊢
    exact .fixBeta hc (ih Δ σ hg) h'
  | fixNat hc _ _ ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    simp only [RTm.subst, ssubst_subst] at h h' ⊢
    exact .fixNat hc h h'
  | fixDiag hc _ _ ih ih' =>
    intro Δ σ hg
    have h' := ih' Δ σ hg
    simp only [RTm.subst, ssubst_subst] at h' ⊢
    exact .fixDiag hc (ih Δ σ hg) h'
  | fixUnique hc ρ hρ hwf _ _ _ iht ihs ih =>
    intro Δ σ hg
    have ht := iht _ σ.lift (admissible_lift hg)
    have h := ih Δ σ hg
    have hs := ihs Δ σ hg
    simp only [csubst, subst_wk, ssubst_subst] at ht hs h ⊢
    exact .fixUnique hc ρ hρ hwf ht hs h
  | congInhale hc _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    simp only [csubst] at h ⊢
    exact .congInhale hc h
  | congExhale hc e hd _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    simp only [csubst] at h ⊢
    exact .congExhale hc (e.subst σ) (fun δ => by rw [RTm.fam_substS]; exact hd _) h
  | congObserve hc e hf _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    simp only [csubst] at h ⊢
    exact .congObserve hc (e.subst σ) (fun δ => by rw [RTm.fam_substS]; exact hf _) h
  | congNew hc _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift (admissible_lift hg)
    simp only [csubst] at h ⊢
    exact .congNew hc (.conseqEq (hq' hc) h (Assn.and_fresh_substS _ σ))
  | ghostAssnInhale hc r hPP' _ ih =>
    intro Δ σ hg; exact .ghostAssnInhale (ε' := 𝓔.one) hc (r.subst σ.lift) (fun δ => hPP' _) (ih Δ σ hg)
  | ghostAssnExhale hc r hPP' _ ih =>
    intro Δ σ hg; exact .ghostAssnExhale (ε' := 𝓔.one) hc (r.subst σ.lift) (fun δ => hPP' _) (ih Δ σ hg)
  | ghostAssnObserve hc r hPP' _ ih =>
    intro Δ σ hg; exact .ghostAssnObserve (ε' := 𝓔.one) hc (r.subst σ.lift) (fun δ => hPP' _) (ih Δ σ hg)

  | par hc _ _ ht hu _ ih₁ ih₂ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift.lift (admissible_lift (admissible_lift hg))
    have h₁ := ih₁ Δ σ hg
    have h₂ := ih₂ Δ σ hg
    simp only [csubst, Assn.substS_ren_wk_lift] at h h₁ h₂ ⊢
    exact .par hc h₁ h₂ (subst_thr ht σ) (subst_thr hu σ) h
  | refillTotal hc e hd ha _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift.lift (admissible_lift (admissible_lift hg))
    simp only [csubst] at h ⊢
    exact .refillTotal hc (e.subst σ) (fun δ => by rw [RTm.fam_substS]; exact hd _)
      (subst_room ha σ.lift) h
  | newInhaleTotal hc ha _ ih =>
    intro Δ σ hg
    have h := ih _ σ.lift.lift (admissible_lift (admissible_lift hg))
    simp only [csubst] at h ⊢
    exact .newInhaleTotal hc (ha.substS σ)
      (.conseq hq h (fun δ _ hw => ⟨hw.1, Assn.fresh_substS σ δ.1 hw.2⟩))
  | ax hc τ F ha =>
    intro Δ σ hg
    simp only [csubst, subst_subst, subst_type_comp, Assn.substS_substS]
    exact .ax hc (τ.comp σ) (F.substS σ) ha
  | replace hc r _ hn hs hnc hv _ _ ihc ih ih' =>
    intro Δ σ hg
    have h := ihc Δ σ hg
    have h₁ := ih Δ σ hg
    have h₂ := ih' Δ σ hg
    simp only [csubst, RTm.subst, subst_skip, subst_swap, subst_ren_wk_lift, subst_fresh₂ σ (hg hc)]
      at h h₁ h₂ ⊢
    exact .replace hc (r.subst σ.lift) h ((map_pred g .nb σ _).mpr hn)
      (fun δ => hs _) (subst_noChoice hnc σ) hv h₁ h₂
  | fixSim hc hf _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ =>
    intro Δ σ hg
    have h₁ := ih₁ Δ σ hg
    have h₂ := ih₂ Δ σ hg
    have h₃ := ih₃ Δ σ hg
    have h₅ := ih₅ Δ σ hg
    have h₆ := ih₆ Δ σ hg
    simp only [csubst, subst_set, ssubst_subst, RTm.subst] at h₁ h₂ h₃ h₅ h₆ ⊢
    exact .fixSim hc hf h₁ h₂ h₃ (ih₄ Δ σ hg) h₅ h₆
  | observeLaw hc e r hf he _ _ ih ih' =>
    intro Δ σ hg
    have h := he.substS σ
    have h' := ih' Δ σ hg
    simp only [csubst, subst_subst₁] at h h' ⊢
    exact .observeLaw hc (e.subst σ) (r.subst σ.lift)
      (fun δ => by rw [RTm.fam_substS]; exact hf _) h (ih Δ σ hg) h'
  | exhaleWeaken hc e r he hd _ _ ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    simp only [csubst] at h h' ⊢
    exact .exhaleWeaken hc (e.subst σ) (r.subst σ.lift) (he.substS σ.lift)
      (fun δ => by rw [RTm.fam_substS]; exact hd _) h h'
  | exhaleInhale hc r hs _ _ ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    simp only [csubst, subst_havoc] at h h' ⊢
    exact .exhaleInhale hc (r.subst σ) (fun δ => hs _) h h'
  | det hc _ hn _ hd _ ih₁ ih₂ ih =>
    intro Δ σ hg
    have h := ih Δ σ hg
    simp only [RTm.subst, subst_wk, Tm.subst_lift_z] at h
    exact .det hc (ih₁ Δ σ hg) ((map_pred g .nb σ _).mpr hn)
      (ih₂ Δ σ hg) ((map_pred g .det σ _).mpr hd) h
  | discard hc r _ hr _ _ ihc ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    have h₁ := ihc Δ σ hg
    simp only [csubst, RTm.subst, subst_wk] at h h' h₁ ⊢
    exact .discard hc (r.subst σ) h₁ ((map_pred g .ro σ _).mpr hr) h h'
  | duplicate hc r _ hr _ _ ihc ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    have h₁ := ihc Δ σ hg
    simp only [csubst, RTm.subst, subst_wk, subst_subst₁] at h h' h₁ ⊢
    exact .duplicate hc (r.subst σ.lift.lift) h₁ ((map_pred g .ro σ _).mpr hr) h h'
  | commuteRo hc r _ hr _ hs _ _ ihc ihd ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    have h₁ := ihc Δ σ hg
    have h₂ := ihd Δ σ hg
    simp only [csubst, RTm.subst, subst_wk, subst_ren_swap] at h h' h₁ h₂ ⊢
    exact .commuteRo hc (r.subst σ.lift.lift) h₁ ((map_pred g .ro σ _).mpr hr)
      h₂ ((map_pred g .ro σ _).mpr hs) h h'
  | newDiscard hc r _ _ ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    simp only [RTm.subst, subst_wk] at h h' ⊢
    exact .newDiscard hc (r.subst σ) h h'
  | exhaleExhale hc hd he _ _ ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    simp only [RTm.subst, Assn.substS_ren_wk_lift, subst_ren_swap] at h h' ⊢
    exact .exhaleExhale hc (fun δ => by rw [RTm.fam_substS]; exact hd _)
      (fun δ => by rw [RTm.fam_substS]; exact he _) h h'
  | inhaleExhale hc r ha hd _ _ ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    simp only [RTm.subst, subst_wk, csubst] at h h' ⊢
    exact .inhaleExhale hc (r.subst σ) (ha.substS σ) (fun δ => by rw [← Assn.substS_wk, RTm.fam_substS]; exact hd _) h h'
  | newInhaleExhale hc r ha hd _ _ ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    simp only [RTm.subst, subst_wk, csubst] at h h' ⊢
    exact .newInhaleExhale hc (r.subst σ) (ha.substS σ) (fun δ => by rw [← Assn.substS_wk, RTm.fam_substS]; exact hd _) h h'
  | newInhale hc r hs _ _ ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    simp only [RTm.subst] at h h' ⊢
    exact .newInhale hc (r.subst σ.lift) hs h h'
  | havocIdem hc hd _ _ ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    simp only [subst_havoc] at h h' ⊢
    exact .havocIdem hc (fun δ => by rw [← Assn.substS_wk, RTm.fam_substS]; exact hd _) h h'
  | havocAbsorb hc he hd _ _ ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    simp only [subst_havoc] at h h' ⊢
    exact .havocAbsorb hc (he.substS σ) (fun δ => by rw [← Assn.substS_wk, RTm.fam_substS]; exact hd _) h h'
  | inhaleInhale hc _ _ ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    simp only [RTm.subst, subst_ren_swap, Assn.substS_ren_wk_lift] at h h' ⊢
    exact .inhaleInhale hc h h'
  | newCommOp hc _ _ ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    simp only [RTm.subst, subst_ren_swap, Tm.subst_wk] at h h' ⊢
    exact .newCommOp hc h h'
  | newCommInhale hc _ _ ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    simp only [RTm.subst, subst_ren_swap, Assn.substS_ren_wk_lift] at h h' ⊢
    exact .newCommInhale hc h h'
  | newCommExhale hc _ _ ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    simp only [RTm.subst, subst_ren_swap, Assn.substS_ren_wk_lift] at h h' ⊢
    exact .newCommExhale hc h h'
  | newCommObserve hc _ _ ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    simp only [RTm.subst, subst_ren_swap, Assn.substS_ren_wk_lift] at h h' ⊢
    exact .newCommObserve hc h h'
  | newCommNew hc _ _ ih ih' =>
    intro Δ σ hg
    have h := ih Δ σ hg
    have h' := ih' Δ σ hg
    simp only [RTm.subst, subst_ren_swap] at h h' ⊢
    exact .newCommNew hc h h'

/-- Simultaneous substitution with both sides of sub-effect reindexed. -/
theorem on_subst (g : EffectSubst 𝓔) {R : Rule → Prop} (hq : R .conseq)
    (hq' : R .congNew → R .conseqEq) {j : Judg I 𝓔} (h : On Sg 𝓔 R j)
    {Δ : Ctx S} (σ : Subst (ctx j) Δ) (hg : Admissible I R σ) :
    On Sg 𝓔 R (subst g j σ) := by
  have ih := substOK g hq hq' h
  cases j <;> exact ih Δ σ hg

/-- Unrestricted derivations admit every support-preserving substitution. -/
theorem der_subst (g : EffectSubst 𝓔) {j : Judg I 𝓔} (h : Der Sg 𝓔 j) {Δ : Ctx S}
    (σ : Subst (ctx j) Δ) (hs : ∀ δ : I.env Δ, supp (𝔸 := 𝔸) (I.substEnv σ δ) = supp δ) :
    Der Sg 𝓔 (subst g j σ) :=
  toDer (on_subst g trivial (fun _ => trivial) (toOn h) σ (fun _ => hs))

/-- S3. Removing the last variable needs no freshness assumption and permits all 123 rules. -/
theorem der_single (g : EffectSubst 𝓔) {j : Judg I 𝓔} (h : Der Sg 𝓔 j)
    {A : S.Ty} (e : ctx j = A :: Γ) (v : Tm S .pure Γ A) :
    Der Sg 𝓔 (subst g j (e.symm ▸ (Subst.id Γ).cons v)) := by
  apply der_subst g h
  generalize ctx j = Γ' at *
  subst Γ'
  exact admissible_single (I := I) (R := fun _ => True) v trivial

/-- S2 for a derivation omitting `replace`. No support condition on the added variable. -/
theorem on_wk (g : EffectSubst 𝓔) {R : Rule → Prop} (hq : R .conseq)
    (hq' : R .congNew → R .conseqEq) (hn : ¬ R .replace)
    {j : Judg I 𝓔} (h : On Sg 𝓔 R j) (A : S.Ty) :
    On Sg 𝓔 R (subst g j (Subst.ofRen (Ren.wk (A := A)))) :=
  on_subst g hq hq' h _ (fun hc => (hn hc).elim)

end SSA.BaseStructure.Proofs
