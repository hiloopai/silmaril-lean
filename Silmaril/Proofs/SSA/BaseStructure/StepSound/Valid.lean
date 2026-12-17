module

public import Silmaril.SSA.BaseStructure.Defs

/-! # Soundness of one base inference

Adapted from Neel Krishnaswami’s *ssa-v2*, `lean/SSA/Ref/Sound.lean`
at `80df7eaef18731316a51ccf036a32b6eb662b033`. See `NOTICES/KrishnaswamiSSA`.
Use validity in place of the recursive premises of his induction on `Der`.
-/

public section

namespace SSA.BaseStructure
open Nom SepAlg Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

theorem Proofs.stepSound {Sg : Specs I} {𝓔 : EffAlg I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
      Sg.ax L r r' P → EqReg L r r' P)
    {c : Rule} {j : Judg I 𝓔} (h : Step Sg 𝓔 Judg.Valid c j) : j.Valid := by
  cases h with
  | stoup => exact ValidLab.stoup _ _
  | fst ih => exact ValidLab.fst ih
  | snd ih => exact ValidLab.snd ih
  | pair ih ih' => exact ValidLab.pair ih ih'
  | top => exact ValidLab.top
  | lam ih => exact ValidLab.lam ih
  | fix ih ih' => exact ValidLab.fix hE hI hW1 ih ih'
  | sletLab ih ih' => exact ValidLab.slet hE hI hW1 ih ih'
  | subLab ih hM => exact ih.sub hM.sound
  | narrowLab ih hL => exact ValidLab.narrow hE ih hL.sound
  | meet ih ih' => exact ValidLab.meet ih ih'
  | exLab ih => exact ValidLab.ex hI hW1 ih
  | frameLab ih F => exact ValidLab.frame hW1 ih F
  | eqEffectLab ih hM ihe ih' => exact ValidLab.eqEffect hE hW1 ih hM ihe.2.2 ih'
  | thenLab ih φ => exact ih.seq φ
  | forgetLab ih => exact ValidLab.forget ih
  | fixTotal ρ hρ hwf ih ih' => exact ValidLab.fixTotal hE hI hW1 ρ hρ hwf ih ih'
  | app ih v hφ => exact (ValidReg.app ih v).subEffect hφ
  | let_ ih => exact ValidReg.let_ (ih.subEffect (𝓔.fx_wk _))
  | letpair ih =>
    exact ValidReg.letpair ((ih.subEffect (𝓔.fx_wk _)).subEffect (𝓔.fx_wk _))
  | @op _ _ _ _ f v e _ _ ε ih =>
    exact (ValidReg.op hE hI hW1 (Sg.sp f) (hSg f) (𝓔.ro_act f v) (𝓔.det_act f v) v e ih).subEffect
      (𝓔.fx_step _ _ id id fun _ => trivial)
  | @opFresh _ _ _ _ f v e _ _ ε hf ih =>
    exact (ValidReg.opFresh hE hI hW1 (Sg.sp f) (by have := hSg f; simpa [hf] using this)
      (𝓔.ro_act f v) (𝓔.det_act f v) v e ih).subEffect (𝓔.fx_step _ _ id id fun _ => trivial)
  | case ih ih' =>
    exact (ValidReg.case (ih.subEffect (𝓔.fx_wk _)) (ih'.subEffect (𝓔.fx_wk _))).subEffect
      (𝓔.fx_join _ _)
  | abort v => exact ValidReg.abort v
  | sletReg ih ih' => exact ValidReg.slet hE hI hW1 ih ih'
  | conseq ih hP => exact ih.conseq hP
  | narrowReg ih hL => exact ValidReg.narrow hE ih hL.sound
  | or ih ih' => exact ValidReg.or ih ih'
  | exReg ih => exact ValidReg.ex hI hW1 (ih.subEffect (𝓔.fx_wk _))
  | bot => exact ValidReg.bot fun _ => holdsL_empty _ _ _ _
  | frameReg ih F => exact ValidReg.frame hW1 ih F
  | inhale ih =>
    exact (ValidReg.inhale hE hI hW1 ih).subEffect (𝓔.fx_step _ _ (𝓔.not_inhale _)
      (𝓔.not_inhale _) (𝓔.not_inhale _))
  | exhale e hdet ih =>
    exact (ValidReg.exhale hE hI hW1 e hdet ih).subEffect (𝓔.fx_step _ _ 𝓔.not_ro_exhale
      (fun _ => trivial) fun _ => trivial)
  | observe e hfun ih =>
    exact (ValidReg.observe hE hI hW1 e hfun ih).subEffect (𝓔.fx_step _ _ (fun _ => trivial)
      (fun _ => trivial) fun _ => trivial)
  | new ih =>
    exact (ValidReg.new hE hI hW1 ih).subEffect (𝓔.fx_step _ _ 𝓔.not_ro_new
      (fun _ => trivial) fun _ => trivial)
  | par ih₁ ih₂ t₁ t₂ ih =>
    exact (ValidReg.par hE hW1 ih₁ ih₂ t₁ t₂ ih).subEffect
      ⟨fun h => (𝓔.not_par _ (𝓔.pred_seq _ _ _ h).1).elim,
        fun h => (𝓔.not_par _ (𝓔.pred_seq _ _ _ h).1).elim,
        fun h => (𝓔.not_par _ (𝓔.pred_seq _ _ _ h).1).elim⟩
  | subEffectReg ih hle => exact ih.subEffect (𝓔.fx_le hle)
  | eqEffectReg ih ihe ih' => exact ValidReg.eqEffect hE hW1 ih ihe.2.2 ih'
  | thenReg ih δ => exact (ih.seq (𝓔.fx δ)).subEffect (𝓔.fx_seq _ _)
  | roInv ih hro F' F δ =>
    exact (ValidReg.roInv hE hW1 ih hro F' F (𝓔.fx δ)).subEffect (𝓔.fx_seq _ _)
  | forgetReg ih => exact ValidReg.forget ih
  | inhaleTotal hav ih =>
    exact (ValidReg.inhaleTotal hE hI hW1 hW2 hav ih).subEffect (𝓔.fx_step _ _ (𝓔.not_inhale _)
      (𝓔.not_inhale _) (𝓔.not_inhale _))
  | refillTotal e hdet hroom ih =>
    exact (ValidReg.refillTotal hE hI hW1 hW2 e hdet hroom ih).subEffect
      ⟨fun h => (𝓔.not_ro_exhale (𝓔.pred_seq _ _ _ h).1).elim,
        fun h => (𝓔.not_inhale _ (𝓔.pred_seq _ _ _ (𝓔.pred_seq _ _ _ h).2).1).elim,
        fun h => (𝓔.not_inhale _ (𝓔.pred_seq _ _ _ (𝓔.pred_seq _ _ _ h).2).1).elim⟩
  | newInhaleTotal hav ih =>
    exact (ValidReg.newInhaleTotal hE hI hW1 hW2 hav ih).subEffect
      ⟨fun h => (𝓔.not_ro_new (𝓔.pred_seq _ _ _ h).1).elim,
        fun h => (𝓔.not_inhale _ (𝓔.pred_seq _ _ _ (𝓔.pred_seq _ _ _ h).2).1).elim,
        fun h => (𝓔.not_inhale _ (𝓔.pred_seq _ _ _ (𝓔.pred_seq _ _ _ h).2).1).elim⟩
  | reflReg ih => exact ⟨ih.none, ih.none, AgreeReg.refl _ _⟩
  | symmReg ih => exact ⟨ih.2.1, ih.1, ih.2.2.symm⟩
  | transReg ih ih' => exact ⟨ih.1, ih'.2.1, ih.2.2.trans ih'.2.2⟩
  | conseqEq ih hP => exact ⟨ih.1.conseq hP, ih.2.1.conseq hP, ih.2.2.conseq hP⟩
  | narrowEq ih hL =>
    exact ⟨ValidReg.narrow hE ih.1 hL.sound, ValidReg.narrow hE ih.2.1 hL.sound,
      ih.2.2⟩
  | orEq ih ih' =>
    exact ⟨ValidReg.or ih.1 ih'.1, ValidReg.or ih.2.1 ih'.2.1, ih.2.2.or ih'.2.2⟩
  | exEq ih =>
    exact ⟨ValidReg.ex hI hW1 ih.1, ValidReg.ex hI hW1 ih.2.1, AgreeReg.ex ih.2.2⟩
  | botEq r r' =>
    exact ⟨ValidReg.bot fun _ => holdsL_empty _ _ _ _,
      ValidReg.bot fun _ => holdsL_empty _ _ _ _, AgreeReg.bot _ _⟩
  | frameEq ih F =>
    exact ⟨ValidReg.frame hW1 ih.1 F, ValidReg.frame hW1 ih.2.1 F, ih.2.2.frame F⟩
  | effEq ih hL => exact (eqReg_congr hL).1 ih
  | reflLab ih => exact ⟨ih.none, ih.none, AgreeLab.refl _ _⟩
  | symmLab ih => exact ⟨ih.2.1, ih.1, ih.2.2.symm⟩
  | transLab ih ih' => exact ⟨ih.1, ih'.2.1, ih.2.2.trans ih'.2.2⟩
  | subEq ih hM =>
    exact ⟨ih.1.sub (hM.sound.set _), ih.2.1.sub (hM.sound.set _), ih.2.2.sub hM.sound⟩
  | narrowEqLab ih hL =>
    exact ⟨ValidLab.narrow hE ih.1 hL.sound, ValidLab.narrow hE ih.2.1 hL.sound,
      ih.2.2⟩
  | frameEqLab ih F =>
    refine ⟨?_, ?_, ih.2.2.frame F⟩
    · rw [LTyR.set_star]
      exact ValidLab.frame hW1 ih.1 F
    · rw [LTyR.set_star]
      exact ValidLab.frame hW1 ih.2.1 F
  | effEqLab ih hL hM => exact (eqLab_congr hL hM).1 ih
  | congFst ih => exact ⟨ValidLab.fst ih.1, ValidLab.fst ih.2.1, AgreeLab.fst ih.2.2⟩
  | congSnd ih => exact ⟨ValidLab.snd ih.1, ValidLab.snd ih.2.1, AgreeLab.snd ih.2.2⟩
  | congPair ih ih' =>
    exact ⟨ValidLab.pair ih.1 ih'.1, ValidLab.pair ih.2.1 ih'.2.1, AgreeLab.pair ih.2.2 ih'.2.2⟩
  | congLam ih => exact ⟨ValidLab.lam ih.1, ValidLab.lam ih.2.1, AgreeLab.lam ih.2.2⟩
  | congFix ih ih' =>
    -- the typings of the bodies, at the stoup with the effects left out
    have h1 := (validLab_none_set_iff Fx.none).2 ih'.1
    have h2 := (validLab_none_set_iff Fx.none).2 ih'.2.1
    exact ⟨ValidLab.fix hE hI hW1 ih.1 h1, ValidLab.fix hE hI hW1 ih.2.1 h2,
      AgreeLab.fix hE hI hW1 (validLab_none_iff.1 ih'.1) ih.2.2 ih'.2.2⟩
  | congSletLab ih ih' =>
    have h1 := (validLab_none_set_iff Fx.none).2 ih'.1
    have h2 := (validLab_none_set_iff Fx.none).2 ih'.2.1
    exact ⟨ValidLab.slet hE hI hW1 ih.1 h1, ValidLab.slet hE hI hW1 ih.2.1 h2,
      AgreeLab.slet hE hI hW1 (validLab_none_iff.1 ih'.1) ih.2.2 ih'.2.2⟩
  | @congApp _ _ _ _ P _ _ _ v v' ih hv =>
    refine ⟨ValidReg.app ih.1 v, ?_, AgreeReg.app ih.2.2 hv⟩
    have h := ValidReg.app ih.2.1 v'
    have e : P.subst v' = P.subst v := Assn.ext (fun γ => by
      show P.sat (γ, I.val v' γ) = P.sat (γ, I.val v γ)
      rw [hv γ])
    rwa [e] at h
  | @congLet _ _ _ _ P v v' _ _ hv ih =>
    refine ⟨ValidReg.let_ ih.1, ValidReg.let_ (ih.2.1.conseq fun γ w hw => ⟨hw.1, ?_⟩),
      AgreeReg.let_ hv ih.2.2⟩
    exact hw.2.trans (hv γ.1).symm
  | @congLetpair _ _ _ _ _ P v v' _ _ hv ih =>
    refine ⟨ValidReg.letpair ih.1, ValidReg.letpair (ih.2.1.conseq fun γ w hw => ⟨hw.1, ?_⟩),
      AgreeReg.letpair hv ih.2.2⟩
    exact (hv γ.1.1).trans hw.2
  | @congOp _ _ _ f v v' e F _ _ hv ih =>
    have hpre : (Sg.sp f).preAt v' e = (Sg.sp f).preAt v e := Assn.ext (fun γ => by
      show (Sg.sp f).pre (I.val v' γ) _ = (Sg.sp f).pre (I.val v γ) _
      rw [hv γ])
    have hpost : (Sg.sp f).postAt v' e = (Sg.sp f).postAt v e := Assn.ext (fun γ => by
      show (Sg.sp f).post (I.val v' γ.1) _ _ = (Sg.sp f).post (I.val v γ.1) _ _
      rw [hv γ.1])
    refine ⟨(ValidReg.op hE hI hW1 (Sg.sp f) (hSg f) (ro := False) (det := False) False.elim
      False.elim v e ih.1).none, ?_, AgreeReg.op hE hI hW1 (Sg.sp f) (hSg f) e hv ih.2.2⟩
    have h := (ValidReg.op hE hI hW1 (Sg.sp f) (hSg f) (ro := False) (det := False) False.elim
      False.elim v' e (F := F) (by rw [hpost]; exact ih.2.1)).none
    rwa [hpre] at h
  | @congCase _ _ _ _ _ P v v' _ _ _ _ hv ih ih' =>
    refine ⟨(ValidReg.case ih.1 ih'.1).none, (ValidReg.case
      (ih.2.1.conseq fun γ w hw => ⟨hw.1, ?_⟩) (ih'.2.1.conseq fun γ w hw => ⟨hw.1, ?_⟩)).none,
      AgreeReg.case hv ih.2.2 ih'.2.2⟩
    · exact (hv γ.1).trans hw.2
    · exact (hv γ.1).trans hw.2
  | congSletReg ih ih' =>
    have h1 := (validReg_none_set_iff Fx.none).2 ih'.1
    have h2 := (validReg_none_set_iff Fx.none).2 ih'.2.1
    exact ⟨ValidReg.slet hE hI hW1 ih.1 h1, ValidReg.slet hE hI hW1 ih.2.1 h2,
      AgreeReg.slet hE hI hW1 ih'.1.typ ih.2.2 ih'.2.2⟩
  | congInhale ih =>
    exact ⟨(ValidReg.inhale hE hI hW1 ih.1).none, (ValidReg.inhale hE hI hW1 ih.2.1).none,
      AgreeReg.inhale hE hI hW1 ih.2.2⟩
  | congExhale e hdet ih =>
    exact ⟨(ValidReg.exhale hE hI hW1 e hdet ih.1).none,
      (ValidReg.exhale hE hI hW1 e hdet ih.2.1).none, AgreeReg.exhale hE hI hW1 e hdet ih.2.2⟩
  | congObserve e hfun ih =>
    exact ⟨(ValidReg.observe hE hI hW1 e hfun ih.1).none,
      (ValidReg.observe hE hI hW1 e hfun ih.2.1).none, AgreeReg.observe hE hI hW1 e hfun ih.2.2⟩
  | congNew ih =>
    exact ⟨(ValidReg.new hE hI hW1 ih.1).none, (ValidReg.new hE hI hW1 ih.2.1).none,
      AgreeReg.new hE hI hW1 ih.2.2⟩
  | andBeta1 ih ih' => exact ⟨ih.none, ih'.none, AgreeLab.of_eq (fun γ => RTm.den_fst_pair _ _ γ) _⟩
  | andBeta2 ih ih' => exact ⟨ih.none, ih'.none, AgreeLab.of_eq (fun γ => RTm.den_snd_pair _ _ γ) _⟩
  | andEta ih ih' => exact ⟨ih.none, ih'.none, AgreeLab.of_eq (fun γ => RTm.den_pair_eta _ γ) _⟩
  | topEta ih ih' => exact ⟨ih.none, ih'.none, AgreeLab.of_eq (fun γ => RTm.den_top_eta _ _ γ) _⟩
  | arrEta ih ih' => exact ⟨ih.none, ih'.none, AgreeLab.of_eq (fun γ => RTm.den_lam_eta _ γ) _⟩
  | stoupBetaLab ih ih' => exact ⟨ih.none, ih'.none, AgreeLab.of_eq (fun γ => RTm.den_slet_beta _ _ γ) _⟩
  | arrBeta ih ih' => exact ⟨ih.none, ih'.none, AgreeReg.of_eq (fun γ => RTm.den_app_lam _ _ γ) _⟩
  | letBeta ih ih' => exact ⟨ih.none, ih'.none, AgreeReg.of_eq (fun γ => RTm.den_let_beta _ _ γ) _⟩
  | prodBeta ih ih' => exact ⟨ih.none, ih'.none, AgreeReg.of_eq (fun γ => RTm.den_pair_beta _ _ _ γ) _⟩
  | prodEta ih ih' => exact ⟨ih.none, ih'.none, AgreeReg.of_eq (fun γ => RTm.den_letpair_eta _ _ γ) _⟩
  | sumBetaL ih ih' => exact ⟨ih.none, ih'.none, AgreeReg.of_eq (fun γ => RTm.den_case_inl _ _ _ γ) _⟩
  | sumBetaR ih ih' => exact ⟨ih.none, ih'.none, AgreeReg.of_eq (fun γ => RTm.den_case_inr _ _ _ γ) _⟩
  | sumEta ih ih' => exact ⟨ih.none, ih'.none, AgreeReg.of_eq (fun γ => RTm.den_case_eta _ _ γ) _⟩
  | stoupBetaReg ih ih' => exact ⟨ih.none, ih'.none, AgreeReg.of_eq (fun γ => RTm.den_slet_beta _ _ γ) _⟩
  | zeroEta u ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.of_eq (fun γ => (I.val u γ).elim) _⟩
  | rewrite r hvw ih ih' => exact ⟨ih.none, ih'.none, AgreeReg.rewrite hvw r⟩
  | fixBeta ih ih' => exact ⟨ih.none, ih'.none, AgreeLab.of_eq (fun γ => RTm.den_fix_beta _ _ γ) _⟩
  | fixNat ih ih' => exact ⟨ih.none, ih'.none, AgreeLab.of_eq (fun γ => RTm.den_fix_nat _ _ _ γ) _⟩
  | fixDiag ih ih' => exact ⟨ih.none, ih'.none, AgreeLab.of_eq (fun γ => RTm.den_fix_diag _ _ γ) _⟩
  | fixUnique ρ hρ hwf iht ihf ihu =>
    exact ⟨ihu.1, ihf.none, AgreeLab.fixUnique hE hI hW1 ρ hρ hwf iht.typ ihu.2.2⟩
  | observeLaw e r hfun hR ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.observeLaw hE hI hW1 e hfun hR r⟩
  | exhaleWeaken e r hPP' hdet ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.exhaleWeaken hE hI hW1 e hPP' hdet r⟩
  | exhaleInhale r hsex ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.exhaleInhale hE hI hW1 hsex r⟩
  | newDiscard r ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.newDiscard hE hI hW1 r _⟩
  | inhaleInhale ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.inhaleInhale hE hI hW1 ih ih'⟩
  | exhaleExhale hdP hdQ ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.exhaleExhale hE hI hW1 hdP hdQ ih ih'⟩
  | newCommOp ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.newCommOp hE hI hW1 ih ih'⟩
  | newCommInhale ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.newCommInhale hE hI hW1 ih ih'⟩
  | newCommExhale ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.newCommExhale hE hI hW1 ih ih'⟩
  | newCommObserve ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.newCommObserve hE hI hW1 ih ih'⟩
  | newCommNew ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.newCommNew hE hI hW1 ih ih'⟩
  | ghostAssnInhale r hPP' ih | ghostAssnExhale r hPP' ih | ghostAssnObserve r hPP' ih =>
    obtain rfl := Assn.ext hPP'
    exact ⟨ih.none, ih.none, AgreeReg.refl _ _⟩
  | inhaleExhale r hav hprec ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.inhaleExhale hE hI hW1 hW2 hav hprec r⟩
  | newInhaleExhale r hav hprec ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.newInhaleExhale hE hI hW1 hW2 hav hprec r⟩
  | newInhale r hsurj ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.newInhale hE hI hW1 hsurj r _⟩
  | havocIdem hprec ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.havocIdem hE hI hW1 hW2 hprec ih⟩
  | havocAbsorb hQQ hprec ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.havocAbsorb hE hI hW1 hW2 hQQ hprec ih⟩
  | ax σ F hax => exact ((hAx _ _ _ _ hax).substS σ).frame hW1 F
  | discard r ihc hro ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.discard hE hI hW1 ihc hro r⟩
  | duplicate r ihc hro ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.duplicate hE hI hW1 ihc hro r⟩
  | commuteRo r ih₁ hro₁ ih₂ hro₂ ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.commuteRo hE hI hW1 ih₁ hro₁ ih₂ hro₂ r⟩
  | det ih hnb ih' hdet ihref =>
    exact ⟨ih.none, ih'.none, AgreeReg.det hE hI hW1 ih hnb ih' hdet ihref.2.2⟩
  | replace r ihc hnb hP hnc hsurj ih ih' =>
    exact ⟨ih.none, ih'.none, AgreeReg.replace hE hI hW1 hsurj ihc hnb hP hnc r⟩
  | fixSim hside iht iht' ihh ih1 ih2 ihsim =>
    exact ⟨ih1.none, ih2.none, AgreeLab.fixSim hE hI hW1 iht iht' ihh hside ihsim.2.2⟩

end SSA.BaseStructure
