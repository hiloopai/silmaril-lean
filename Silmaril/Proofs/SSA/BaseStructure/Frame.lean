module

public import Silmaril.SSA.BaseStructure.Defs
import Silmaril.Proofs.SSA.BaseStructure.Rules
import Silmaril.Proofs.SSA.BaseStructure.Then

/-!
# S5 and simultaneous elimination

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

/-- A rule of `R` that is not `frame`. -/
local macro "ok " h:ident : term =>
  `((⟨$h, by decide, by decide, by decide, by decide⟩ : Rule.NoFrame _ _))

/-- (S5), in the form of the induction. -/
theorem frameOK {R : Rule → Prop} {j : Judg I 𝓔}
    (f : FrameLaw 𝓔)
    (h : On Sg 𝓔 R j) : FrameOK Sg (Rule.NoFrame R) j := by
  induction h with
  | stoup hc => intro F; exact .stoup (ok hc)
  | fst hc _ ih => intro F; exact .fst (ok hc) (ih F)
  | snd hc _ ih => intro F; exact .snd (ok hc) (ih F)
  | pair hc _ _ ih ih' => intro F; exact .pair (ok hc) (ih F) (ih' F)
  | top hc => intro F; exact .top (ok hc)
  | lam hc _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star] at h
    exact .lam (ok hc) h
  | fix hc _ _ ih ih' => intro F; exact .fix (ok hc) (ih F) (ih' F)
  | fixTotal hc ρ hρ hwf _ _ ih ih' =>
    intro F
    have h := ih' F.wk
    simp only [LTyR.star_prod, ← LTyR.wk_star, LTyR.lower_star_wk] at h
    rw [LTyR.ex_star]
    exact .fixTotal (ok hc) ρ hρ hwf (ih F) h
  | forgetLab hc _ ih => intro F; exact .forgetLab (ok hc) (ih F)
  | sletLab hc _ _ ih ih' => intro F; exact .sletLab (ok hc) (ih F) (ih' F)
  | subLab hc _ hM ih => intro F; exact .subLab (ok hc) (ih F) (hM.star F)
  | narrowLab hc _ hL ih => intro F; exact .narrowLab (ok hc) (ih F) (hL.star F)
  | meet hc _ _ ih ih' =>
    intro F
    rw [LTyR.meet_star]
    exact .meet (ok hc) (ih F) (ih' F)
  | frameLab _ _ F₀ ih =>
    intro F
    rw [LTyR.star_assoc, LTyR.star_assoc]
    exact ih (F₀.star F)
  | exLab hc _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star] at h
    rw [LTyR.ex_star]
    exact .exLab (ok hc) h
  | app hc _ v hφ ih => intro F; exact .app (ok hc) (ih F) v hφ
  | let_ hc _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_eqTop _)] at h
    exact .let_ (ok hc) h
  | letpair hc _ ih =>
    intro F
    have h := ih F.wk.wk
    rw [← LTyR.wk_star, ← LTyR.wk_star, ← Assn.pure_wk₂_eq (Assn.isPure_pairTop _)] at h
    exact .letpair (ok hc) h
  | case hc _ _ ih ih' =>
    intro F
    have h := ih F.wk
    have h' := ih' F.wk
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inlTop _)] at h
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inrTop _)] at h'
    exact .case (ok hc) h h'
  | abort hc v => intro F; exact .abort (ok hc) v
  | sletReg hc _ _ ih ih' => intro F; exact .sletReg (ok hc) (ih F) (ih' F)
  | conseq hc _ hP ih => intro F; exact .conseq (ok hc) (ih F) (Assn.star_mono_left hP F)
  | narrowReg hc _ hL ih => intro F; exact .narrowReg (ok hc) (ih F) (hL.star F)
  | or hc _ _ ih ih' =>
    intro F
    rw [Assn.or_star_eq]
    exact .or (ok hc) (ih F) (ih' F)
  | bot hc =>
    intro F
    rw [Assn.bot_star_eq]
    exact .bot (ok hc)
  | frameReg _ _ F₀ ih =>
    intro F
    rw [LTyR.star_assoc, Std.star_assoc _ F₀ F]
    exact ih (F₀.star F)
  | exReg hc _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star] at h
    rw [Std.ex_star]
    exact .exReg (ok hc) h
  | forgetReg hc _ ih => intro F; exact .forgetReg (ok hc) (ih F)
  | @op hc μ _ _ _ _ v e F₀ _ _ _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at h
    rw [Std.star_assoc _ F₀ F]
    exact .op (ok hc) v e h
  | @opFresh hc μ _ _ _ _ v e F₀ _ _ hf _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.pure_assoc_wk_eq Assn.isPure_fresh] at h
    rw [Std.star_assoc _ F₀ F]
    exact .opFresh (ok hc) v e hf h
  | inhale hc _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at h
    exact .inhale (ok hc) h
  | inhaleTotal hc hav _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at h
    exact .inhaleTotal (ok hc) hav h
  | @exhale hc μ _ _ _ _ _ F₀ _ _ e hd _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_eqTop _)] at h
    rw [Std.star_assoc _ F₀ F]
    exact .exhale (ok hc) e hd h
  | @observe hc μ _ _ _ _ _ F₀ _ _ e hf _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.pure_assoc_wk'_eq (Assn.isPure_eqTop _)] at h
    rw [Std.star_assoc _ F₀ F]
    exact .observe (ok hc) e hf h
  | new hc _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq Assn.isPure_fresh] at h
    exact .new (ok hc) h
  | subEffectReg hc _ hle ih =>
    intro F
    exact .subEffectReg (ok hc) (ih F) (f F hle)
  | thenReg hc _ δ ih =>
    intro F
    rw [LTyR.seq_star]
    exact .thenReg (ok hc) (ih F) δ
  | thenLab hc _ δ ih =>
    intro F
    rw [LTyR.seq_star, LTyR.seq_star]
    exact .thenLab (ok hc) (ih F) δ
  | roInv hc _ hro F' F₀ δ ih =>
    intro F
    have h := ih Assn.emp
    rw [LTyR.star_emp, Std.star_emp] at h
    rw [LTyR.seq_star, LTyR.star_assoc, Std.star_assoc _ F₀ F]
    exact .roInv (ok hc) h hro F' (F₀.star F) δ

  | eqEffectReg hc _ _ _ ih ihe ih' =>
    intro F; exact .eqEffectReg (ok hc) (ih F) (ihe F) (ih' F)
  | eqEffectLab hc _ hM _ _ ih ihe ih' =>
    intro F; exact .eqEffectLab (ok hc) (ih F) (LTyR.star_set_eq hM F) (ihe F) (ih' F)
  | reflReg hc _ ih => intro F; exact .reflReg (ok hc) (ih F)
  | symmReg hc _ ih => intro F; exact .symmReg (ok hc) (ih F)
  | transReg hc _ _ ih ih' => intro F; exact .transReg (ok hc) (ih F) (ih' F)
  | conseqEq hc _ hP ih => intro F; exact .conseqEq (ok hc) (ih F) (Assn.star_mono_left hP F)
  | narrowEq hc _ hL ih => intro F; exact .narrowEq (ok hc) (ih F) (hL.star F)
  | orEq hc _ _ ih ih' =>
    intro F
    rw [Assn.or_star_eq]
    exact .orEq (ok hc) (ih F) (ih' F)
  | exEq hc _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star] at h
    rw [Std.ex_star]
    exact .exEq (ok hc) h
  | botEq hc r s =>
    intro F
    rw [Assn.bot_star_eq]
    exact .botEq (ok hc) r s
  | frameEq _ _ F₀ ih =>
    intro F
    rw [LTyR.star_assoc, Std.star_assoc _ F₀ F]
    exact ih (F₀.star F)
  | effEq hc _ hL ih => intro F; exact .effEq (ok hc) (ih F) (LTyR.star_set_eq hL F)
  | reflLab hc _ ih => intro F; exact .reflLab (ok hc) (ih F)
  | symmLab hc _ ih => intro F; exact .symmLab (ok hc) (ih F)
  | transLab hc _ _ ih ih' => intro F; exact .transLab (ok hc) (ih F) (ih' F)
  | subEq hc _ hM ih => intro F; exact .subEq (ok hc) (ih F) (hM.star F)
  | narrowEqLab hc _ hL ih => intro F; exact .narrowEqLab (ok hc) (ih F) (hL.star F)
  | frameEqLab _ _ F₀ ih =>
    intro F
    rw [LTyR.star_assoc, LTyR.star_assoc]
    exact ih (F₀.star F)
  | effEqLab hc _ hL hM ih =>
    intro F
    exact .effEqLab (ok hc) (ih F) (LTyR.star_set_eq hL F) (LTyR.star_set_eq hM F)
  | congFst hc _ ih => intro F; exact .congFst (ok hc) (ih F)
  | congSnd hc _ ih => intro F; exact .congSnd (ok hc) (ih F)
  | congPair hc _ _ ih ih' => intro F; exact .congPair (ok hc) (ih F) (ih' F)
  | congLam hc _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star] at h
    exact .congLam (ok hc) h
  | congFix hc _ _ ih ih' => intro F; exact .congFix (ok hc) (ih F) (ih' F)
  | congSletLab hc _ _ ih ih' => intro F; exact .congSletLab (ok hc) (ih F) (ih' F)
  | congApp hc _ v ih => intro F; exact .congApp (ok hc) (ih F) v
  | congLet hc hv _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_eqTop _)] at h
    exact .congLet (ok hc) hv h
  | congLetpair hc hv _ ih =>
    intro F
    have h := ih F.wk.wk
    rw [← LTyR.wk_star, ← LTyR.wk_star, ← Assn.pure_wk₂_eq (Assn.isPure_pairTop _)] at h
    exact .congLetpair (ok hc) hv h
  | @congOp hc _ _ _ _ _ _ e F₀ _ _ hv _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at h
    rw [Std.star_assoc _ F₀ F]
    exact .congOp (ok hc) e hv h
  | congCase hc hv _ _ ih ih' =>
    intro F
    have h := ih F.wk
    have h' := ih' F.wk
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inlTop _)] at h
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inrTop _)] at h'
    exact .congCase (ok hc) hv h h'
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
  | fixUnique hc ρ hρ hwf _ _ _ iht ihs ih =>
    intro F
    have ht := iht F.wk
    simp only [LTyR.star_prod, ← LTyR.wk_star, LTyR.lower_star_wk] at ht
    have h := ih F
    have hs := ihs F
    rw [LTyR.ex_star] at h hs ⊢
    exact .fixUnique (ok hc) ρ hρ hwf ht hs h
  | congInhale hc _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at h
    exact .congInhale (ok hc) h
  | @congExhale hc _ _ _ _ _ F₀ _ _ e hd _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_eqTop _)] at h
    rw [Std.star_assoc _ F₀ F]
    exact .congExhale (ok hc) e hd h
  | @congObserve hc _ _ _ _ _ F₀ _ _ e hf _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.pure_assoc_wk'_eq (Assn.isPure_eqTop _)] at h
    rw [Std.star_assoc _ F₀ F]
    exact .congObserve (ok hc) e hf h
  | congNew hc _ ih =>
    intro F
    have h := ih F.wk
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq Assn.isPure_fresh] at h
    exact .congNew (ok hc) h
  | ghostAssnInhale hc r hPP' _ ih => intro F; exact .ghostAssnInhale (ε' := 𝓔.one) (ok hc) r hPP' (ih F)
  | ghostAssnExhale hc r hPP' _ ih => intro F; exact .ghostAssnExhale (ε' := 𝓔.one) (ok hc) r hPP' (ih F)
  | ghostAssnObserve hc r hPP' _ ih => intro F; exact .ghostAssnObserve (ε' := 𝓔.one) (ok hc) r hPP' (ih F)

  | par hc _ _ ht hu _ ih₁ ih₂ ih =>
    intro F
    have h₁ := ih₁ Assn.emp
    have h₂ := ih₂ Assn.emp
    rw [LTyR.star_emp, Std.star_emp] at h₁ h₂
    have h := ih F.wk.wk
    rw [← LTyR.wk_star, ← LTyR.wk_star, Std.star_assoc] at h
    rw [Std.star_assoc]
    exact .par (ok hc) h₁ h₂ ht hu h
  | refillTotal hc e hd ha _ ih =>
    intro F
    have h := ih F.wk.wk
    rw [← LTyR.wk_star, ← LTyR.wk_star,
      ← Assn.and_pure_star_eq (fun _ _ _ hp => hp), Std.star_assoc] at h
    rw [Std.star_assoc]
    exact .refillTotal (ok hc) e hd ha h
  | newInhaleTotal hc ha _ ih =>
    intro F
    have h := ih F.wk.wk
    rw [← LTyR.wk_star, ← LTyR.wk_star,
      ← Assn.and_pure_star_eq (fun _ _ _ hp => hp), Std.star_assoc] at h
    exact .newInhaleTotal (ok hc) ha h
  | ax hc σ G ha =>
    intro F
    rw [LTyR.star_assoc, Std.star_assoc]
    exact .ax (ok hc) σ (G.star F) ha
  | replace hc r _ hnb hs hn hv _ _ ihc ih ih' =>
    intro F
    have h := ihc Assn.emp
    rw [LTyR.star_emp, Std.star_emp] at h
    have h₁ := ih F
    have h₂ := ih' F
    rw [Std.star_assoc] at h₁ h₂ ⊢
    exact .replace (ok hc) r h hnb hs hn hv h₁ h₂
  | fixSim hc hf _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ =>
    intro F
    have h₁ := i₁ F
    have h₂ := i₂ F
    have h₃ := i₃ F
    simp only [← LTyR.set_star, LTyR.star_prod] at h₁ h₂ h₃
    exact .fixSim (ok hc) hf h₁ h₂ h₃ (i₄ F) (i₅ F) (i₆ F)
  | observeLaw hc e r hf he _ _ ih ih' =>
    intro F
    refine .observeLaw (ok hc) e r hf ?_ (ih F) (ih' F)
    have h := Assn.star_mono_left he F
    rw [Std.star_assoc] at h
    intro γ w hw
    obtain ⟨p, q, hp, _, hj⟩ := h γ hw
    exact ⟨p, q, hp, Set.mem_univ _, hj⟩
  | exhaleWeaken hc e r he hd _ _ ih ih' =>
    intro F
    have h := ih F
    have h' := ih' F
    rw [Std.star_assoc] at h h' ⊢
    exact .exhaleWeaken (ok hc) e r he hd h h'
  | exhaleInhale hc r hs _ _ ih ih' =>
    intro F
    have h := ih F
    have h' := ih' F
    rw [Std.star_assoc] at h h' ⊢
    exact .exhaleInhale (ok hc) r hs h h'
  | discard hc r _ hr _ _ ihc ih ih' =>
    intro F; exact .discard (ok hc) r (ihc F) hr (ih F) (ih' F)
  | duplicate hc r _ hr _ _ ihc ih ih' =>
    intro F; exact .duplicate (ok hc) r (ihc F) hr (ih F) (ih' F)
  | commuteRo hc r _ hr _ hr' _ _ i₁ i₂ ih ih' =>
    intro F; exact .commuteRo (ok hc) r (i₁ F) hr (i₂ F) hr' (ih F) (ih' F)
  | det hc _ hn _ hd _ i₁ i₂ ih =>
    intro F; exact .det (ok hc) (i₁ F) hn (i₂ F) hd (ih F)
  | newDiscard hc r _ _ ih ih' =>
    intro F; exact .newDiscard (ok hc) r (ih F) (ih' F)
  | exhaleExhale hc hd he _ _ ih ih' =>
    intro F; exact .exhaleExhale (ok hc) hd he (ih F) (ih' F)
  | inhaleExhale hc r ha hd _ _ ih ih' =>
    intro F; exact .inhaleExhale (ok hc) r ha hd (ih F) (ih' F)
  | newInhaleExhale hc r ha hd _ _ ih ih' =>
    intro F; exact .newInhaleExhale (ok hc) r ha hd (ih F) (ih' F)
  | newInhale hc r hs _ _ ih ih' =>
    intro F; exact .newInhale (ok hc) r hs (ih F) (ih' F)
  | havocIdem hc hd _ _ ih ih' =>
    intro F; exact .havocIdem (ok hc) hd (ih F) (ih' F)
  | havocAbsorb hc he hd _ _ ih ih' =>
    intro F; exact .havocAbsorb (ok hc) he hd (ih F) (ih' F)
  | inhaleInhale hc _ _ ih ih' =>
    intro F; exact .inhaleInhale (ok hc) (ih F) (ih' F)
  | newCommOp hc _ _ ih ih' =>
    intro F; exact .newCommOp (ok hc) (ih F) (ih' F)
  | newCommInhale hc _ _ ih ih' =>
    intro F; exact .newCommInhale (ok hc) (ih F) (ih' F)
  | newCommExhale hc _ _ ih ih' =>
    intro F; exact .newCommExhale (ok hc) (ih F) (ih' F)
  | newCommObserve hc _ _ ih ih' =>
    intro F; exact .newCommObserve (ok hc) (ih F) (ih' F)
  | newCommNew hc _ _ ih ih' =>
    intro F; exact .newCommNew (ok hc) (ih F) (ih' F)

/-- S5 preserves every other rule restriction exactly. -/
theorem noFrame {R : Rule → Prop} {j : Judg I 𝓔} (f : FrameLaw 𝓔)
    (h : On Sg 𝓔 R j) : On Sg 𝓔 (Rule.NoFrame R) j := by
  have ih := frameOK f h
  cases j <;> simpa only [LTyR.star_emp, Std.star_emp] using ih Assn.emp

/-- All four base frame rules can be removed at once. -/
theorem der_iff_noFrame (f : FrameLaw 𝓔) {j : Judg I 𝓔} :
    Der Sg 𝓔 j ↔ On Sg 𝓔 (Rule.NoFrame (fun _ => True)) j :=
  ⟨fun h => noFrame f (toOn h), toDer⟩

/-- Neither elimination reintroduces the other's excluded rules. -/
theorem der_iff_noThen_noFrame (f : ThenLaws 𝓔) (rep : Represents 𝓔) (g : FrameLaw 𝓔)
    {j : Judg I 𝓔} :
    Der Sg 𝓔 j ↔ On Sg 𝓔 (Rule.NoFrame (fun c => c ≠ .thenReg ∧ c ≠ .thenLab)) j :=
  ⟨fun h => noFrame g ((der_iff_noThen f rep).mp h), toDer⟩
end SSA.BaseStructure.Proofs
