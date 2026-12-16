module

public import Silmaril.SSA.Refinement.Guarded.Defs

/-!
Outer steps, adapted from Krishnaswami’s `SC/Conc/Sound` at `146c6de8`.

**Neel Krishnaswami**, *ssa-v2*, concurrent refinement §§4.3, 4.12 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

namespace Proofs

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  (H : Conditions I) (inputs : Inputs Sg 𝓔 Ax)

include inputs in
theorem step {j : CJudg T 𝓔} {c : CRuleD16} (hc : Allowed j c)
    (h : CStep Sg 𝓔 Ax (fun i => i.Sem (fun _ => H.outer T) H.eff) c j) :
    j.Sem (fun _ => H.outer T) H.eff := by
  obtain ⟨flag, noDet, noUnif, guard⟩ := hc
  have hE := H.equivariant
  have hW1 := H.support
  have hI := H.noInvent
  have hL := H.localAct
  have hSg := inputs.specs
  have hfr : ∀ f, Sg.fresh f → (Sg.sp f).Valid True := fun f hf a b h hh g w hj => by
    obtain ⟨O, h1, h2, h3⟩ := hSg f a b h hh g w hj
    refine ⟨O, h1, h2, fun o ho => ?_⟩
    obtain ⟨B, x, h', w', e1, e2, e3, e4, e5, e6⟩ := h3 o ho
    exact ⟨B, x, h', w', e1, e2, e3, e4, e5, fun _ => e6 hf⟩
  cases h with
  | reflReg ih => exact CEqReg.refl hE hW1 ih.1
  | symmReg ih => exact CEqReg.symm ih
  | transReg ih ih' => exact CEqReg.trans ih ih'
  | eqConseq ih hP => exact CEqReg.conseq ih hP
  | eqNarrowReg ih hL => exact CEqReg.narrow ih hL.sound.1
  | eqOr ih ih' => exact CEqReg.or ih ih'
  | eqEx ih => exact CEqReg.ex ih
  | eqBot => exact CEqReg.bot
  | eqFrameReg ih F => exact CEqReg.frame hW1 ih F
  | effReg ih hL => exact CEqReg.narrow ih fun γ e => (LTyR.at_eq_of_set_eq hL γ e).subset
  | reflLab ih => exact CEqLab.refl hE hW1 ih.1
  | symmLab ih => exact CEqLab.symm ih
  | transLab ih ih' => exact CEqLab.trans ih ih'
  | eqSubLab ih hM => exact CEqLab.sub ih hM.sound.1
  | eqNarrowLab ih hL => exact CEqLab.narrow ih hL.sound.1
  | eqFrameLab ih F => exact CEqLab.frame hW1 ih F
  | effLab ih hL hM =>
    exact CEqLab.sub (CEqLab.narrow ih fun γ e => (LTyR.at_eq_of_set_eq hL γ e).subset)
      fun γ e => (LTyR.at_eq_of_set_eq hM γ e).superset
  | eqMeet ih ih' => exact CEqLab.meet ih ih'
  | eqExLab ih => exact CEqLab.exLab ih
  | congFst ih => exact CEqLab.fst ih
  | congSnd ih => exact CEqLab.snd ih
  | congPair ih ih' => exact CEqLab.pair ih ih'
  | congLam φ ih => exact CEqLab.lam φ ih
  | congFix ih ih' => exact CEqLab.fix ih ih'
  | congSletLab ih ih' => exact CEqLab.slet ih ih'
  | congApp ih v => exact CEqReg.app ih v
  | congLet ih => exact CEqReg.let_ ih
  | congLetpair ih => exact CEqReg.letpair ih
  | congOp v e ih => exact CEqReg.op hE hW1 hI hL _ (hSg _) v e ih
  | congOpFresh v e hf ih => exact CEqReg.opFresh hE hW1 hI hL _ (hfr _ hf) v e ih
  | congCase ih ih' => exact CEqReg.case ih ih'
  | congSletReg ih ih' => exact CEqReg.slet ih ih'
  | andBeta1 ih _ => exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_fst_pair _ _ γ
  | andBeta2 ih _ => exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_snd_pair _ _ γ
  | andEta ih _ => exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_pair_eta _ γ
  | topEta ih _ => exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_top_eta _ .top γ
  | arrEta ih _ => exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_lam_eta _ γ
  | stoupBetaLab ih _ => exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_slet_beta _ _ γ
  | @arrBeta _ _ _ _ _ _ _ _ _ r v ih _ =>
    exact CEqReg.of_eq hE hW1 ih.1 fun γ _ => CTm.den_app_lam r v γ
  | @letBeta _ _ _ _ _ _ _ _ _ r v ih _ =>
    exact CEqReg.of_eq hE hW1 ih.1 fun γ _ => CTm.den_let_beta r v γ
  | @prodBeta _ _ _ _ _ _ _ _ _ _ r v w ih _ =>
    exact CEqReg.of_eq hE hW1 ih.1 fun γ _ => CTm.den_pair_beta r v w γ
  | @prodEta _ _ _ _ _ _ _ _ _ _ r v ih _ =>
    exact CEqReg.of_eq hE hW1 ih.1 fun γ _ => CTm.den_letpair_eta r v γ
  | @sumBetaL _ _ _ _ _ _ _ _ _ _ v r₁ r₂ ih _ =>
    exact CEqReg.of_eq hE hW1 ih.1 fun γ _ => CTm.den_case_inl v r₁ r₂ γ
  | @sumBetaR _ _ _ _ _ _ _ _ _ _ v r₁ r₂ ih _ =>
    exact CEqReg.of_eq hE hW1 ih.1 fun γ _ => CTm.den_case_inr v r₁ r₂ γ
  | @sumEta _ _ _ _ _ _ _ _ _ _ v r ih _ =>
    exact CEqReg.of_eq hE hW1 ih.1 fun γ _ => CTm.den_case_eta v r γ
  | @stoupBetaReg _ _ _ _ _ _ _ _ _ t r ih _ =>
    exact CEqReg.of_eq hE hW1 ih.1 fun γ _ => CTm.den_slet_beta t r γ
  | @zeroEta _ _ _ _ _ _ _ _ r r' u ih _ =>
    exact CEqReg.of_eq hE hW1 ih.1 fun γ _ => CTm.den_zero_eta u r r' γ
  | rewrite r hvw ih _ => exact CEqReg.of_eq hE hW1 ih.1 fun γ hne => CTm.den_rewrite r (hvw γ hne)
  | fixBeta ih _ => exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_fix_beta _ _ γ
  | fixNat ih _ => exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_fix_nat _ _ _ γ
  | fixDiag ih _ => exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_fix_diag _ _ γ
  | fixUnique ρ hρ hwf ihs iht ih => exact CEqLab.fixUnique hE hW1 ρ hρ hwf ihs.1 iht.1 ih
  | fixUnif => exact (noUnif rfl).elim
  | fixUnifN hp hk ihs iht iht' ihh ih =>
    exact CEqLab.fixUnifN hE hW1 (Guarded.unifN H) hp hk ihs.1 iht.1 iht'.1
      ihh.1 ih
  | det => exact (noDet rfl).elim
  | congObserve e hfun ih => exact CEqReg.observe hE hW1 e hfun ih
  | ghostAssnObserve r hPP' ih =>
    obtain rfl := Assn.ext hPP'
    exact CEqReg.refl hE hW1 ih.1
  | congFork hΦ hent hP ih ih' =>
    exact CEqReg.fork hE hW1 hP (CEqReg.conseq ih (hΦ.and_ceil_entails hent)) ih'
  | congJoin ih => exact CEqReg.join hE hW1 ih
  | congDetach he ih => exact CEqReg.detach hE hW1 he ih
  | congNewlock hR ih => exact CEqReg.newlock hE hW1 hR ih
  | congAcquire ih => exact CEqReg.acquire hE hW1 ih
  | congRelease ih => exact CEqReg.release hE hW1 ih
  | congDestroy ih => exact CEqReg.destroy hE hW1 ih
  | @law b _ _ _ _ _ _ _ _ _ _ hl ihT ih ih' =>
    change b = true at flag
    subst b
    exact Guarded.law H inputs.typed (hl.mono fun j hj => (ihT j hj).valid)
      (guard rfl) ih.1 ih'.1
  | _ => cases flag

end Proofs

end Ref.Guarded

end SSA.Interpreted
