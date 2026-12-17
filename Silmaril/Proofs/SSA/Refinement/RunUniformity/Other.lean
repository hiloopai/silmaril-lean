module

public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.Sound.Thms

/-!
# Soundness of the revised equation steps apart from unrestricted uniformity

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref.RunUniformity

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

namespace Proofs

/-- The equation cases of Neel Krishnaswami's `SC/Conc/Sound.lean`
specialized to one non-uniformity rule. Typing validity is established
independently, including for effect replacement. -/
theorem other (E : EqSem T) {Es : EffSem I}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hLaw : ∀ b, E.SatRun Es 𝓔 Ax b) (hDet : E.DetSound Es) (hUN : E.UnifN)
    {j : CJudg T 𝓔} {c : CRuleD16} (hn : c ≠ .fixUnif)
    (valid : j.Valid Es) (hs : CStep Sg.lift 𝓔 Ax (CJudg.Sem (fun _ => E) Es) c j) :
    j.Sem (fun _ => E) Es := by
  have hfr : ∀ f, Sg.fresh f → (Sg.sp f).Valid True := fun f hf a b h hh g w hj => by
    obtain ⟨O, h1, h2, h3⟩ := hSg f a b h hh g w hj
    refine ⟨O, h1, h2, fun o ho => ?_⟩
    obtain ⟨B, x, h', w', e1, e2, e3, e4, e5, e6⟩ := h3 o ho
    exact ⟨B, x, h', w', e1, e2, e3, e4, e5, fun _ => e6 hf⟩
  cases hs with
  | reflReg ih =>
    exact CEqReg.refl hE hW1 ih.1
  | symmReg ih =>
    exact CEqReg.symm ih
  | transReg ih ih' =>
    exact CEqReg.trans ih ih'
  | eqConseq ih hP =>
    exact CEqReg.conseq ih hP
  | eqNarrowReg ih hL =>
    exact CEqReg.narrow ih hL.sound.1
  | eqOr ih ih' =>
    exact CEqReg.or ih ih'
  | eqEx ih =>
    exact CEqReg.ex ih
  | eqBot =>
    exact CEqReg.bot
  | eqFrameReg ih F =>
    exact CEqReg.frame hW1 ih F
  | effReg ih hL =>
    exact CEqReg.narrow ih fun γ e => (LTyR.at_eq_of_set_eq hL γ e).subset
  | reflLab ih =>
    exact CEqLab.refl hE hW1 ih.1
  | symmLab ih =>
    exact CEqLab.symm ih
  | transLab ih ih' =>
    exact CEqLab.trans ih ih'
  | eqSubLab ih hM =>
    exact CEqLab.sub ih hM.sound.1
  | eqNarrowLab ih hL =>
    exact CEqLab.narrow ih hL.sound.1
  | eqFrameLab ih F =>
    exact CEqLab.frame hW1 ih F
  | effLab ih hL hM =>
    exact CEqLab.sub (CEqLab.narrow ih fun γ e => (LTyR.at_eq_of_set_eq hL γ e).subset)
      fun γ e => (LTyR.at_eq_of_set_eq hM γ e).superset
  | eqMeet ih ih' =>
    exact CEqLab.meet ih ih'
  | eqExLab ih =>
    exact CEqLab.exLab ih
  | congFst ih =>
    exact CEqLab.fst ih
  | congSnd ih =>
    exact CEqLab.snd ih
  | congPair ih ih' =>
    exact CEqLab.pair ih ih'
  | congLam φ ih =>
    exact CEqLab.lam φ ih
  | congFix ih ih' =>
    exact CEqLab.fix ih ih'
  | congSletLab ih ih' =>
    exact CEqLab.slet ih ih'
  | congApp ih v =>
    exact CEqReg.app ih v
  | congLet ih =>
    exact CEqReg.let_ ih
  | congLetpair ih =>
    exact CEqReg.letpair ih
  | congOp _ v e _ hex ih =>
    exact CEqReg.op hE hW1 hI hL _ (hSg _) v e (ih.conseq (Spec.lift_post_entails hex))
  | congOpFresh _ v e hf _ hex ih =>
    exact CEqReg.opFresh hE hW1 hI hL _ (hfr _ hf) v e
      (ih.conseq (Spec.lift_post_entails_fresh hex))
  | congCase ih ih' =>
    exact CEqReg.case ih ih'
  | congSletReg ih ih' =>
    exact CEqReg.slet ih ih'
  | andBeta1 ih _ =>
    exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_fst_pair _ _ γ
  | andBeta2 ih _ =>
    exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_snd_pair _ _ γ
  | andEta ih _ =>
    exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_pair_eta _ γ
  | topEta ih _ =>
    exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_top_eta _ .top γ
  | arrEta ih _ =>
    exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_lam_eta _ γ
  | stoupBetaLab ih _ =>
    exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_slet_beta _ _ γ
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
  | rewrite r hvw ih _ =>
    exact CEqReg.of_eq hE hW1 ih.1 fun γ hne => CTm.den_rewrite r (hvw γ hne)
  | fixBeta ih _ =>
    exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_fix_beta _ _ γ
  | fixNat ih _ =>
    exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_fix_nat _ _ _ γ
  | fixDiag ih _ =>
    exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_fix_diag _ _ γ
  | fixUnique ρ hρ hwf ihs iht ih =>
    exact CEqLab.fixUnique hE hW1 ρ hρ hwf ihs.1 iht.1 ih
  | fixUnif => exact (hn rfl).elim
  | fixUnifN hp hk ihs iht iht' ihh ih =>
    exact CEqLab.fixUnifN hE hW1 hUN hp hk ihs.1 iht.1 iht'.1
      ihh.1 ih
  | det ih hnb ih' hdet hnb' ihe =>
    exact hDet ih.1 ih.2 (𝓔.has_fx.2 hnb) ih'.1 ih'.2 (𝓔.has_fx.2 hdet)
      (𝓔.has_fx.2 hnb')
      ihe
  | congObserve e hfun hobs ih =>
    exact CEqReg.observe hE hW1 e hfun hobs ih
  | ghostAssnObserve r hPP' ih =>
    obtain rfl := Assn.ext hPP'
    exact CEqReg.refl hE hW1 ih.1
  | congFork hΦ hent hP ih ih' =>
    exact CEqReg.fork hE hW1 hP (ih.conseq (hΦ.and_ceil_entails hent)) ih'
  | congJoin ih =>
    exact CEqReg.join hE hW1 ih
  | congDetach he ih =>
    exact CEqReg.detach hE hW1 he ih
  | congNewlock hR ih =>
    exact CEqReg.newlock hE hW1 hR ih
  | congAcquire ih =>
    exact CEqReg.acquire hE hW1 ih
  | congRelease ih =>
    exact CEqReg.release hE hW1 ih
  | congDestroy ih =>
    exact CEqReg.destroy hE hW1 ih
  | law hl ihT ih ih' =>
    exact hLaw _ (hl.mono fun j hj => (ihT j hj).valid) ih.1 ih'.1
  | _ => exact valid

end Proofs

end Ref.RunUniformity

end SSA.RunOrder
