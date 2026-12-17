module

public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.SoundEqRuns.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.SafetySound.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/SoundEqRuns.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.Ref

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.proof_soundIn_runsSeg (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → SSA.SC.EqSemRuns T)
    {Es : EffSem I}
    {R : Bool → CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.Sat (E b) Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : ∀ b, R b .det → (E b).DetSound Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, R b .roInv → ∀ μ, (𝒮.rel μ).RoInvAt Es μ)
    (hRoT : ∀ b, R b .roInvTot → (𝒮.rel .tot).RoInvAt Es .tot)
    (h𝒮 : Vff77e904.Ref.Safety.Moded.ToRuns 𝒮 𝓔)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SemInRunsSeg 𝒮 E Es := by
  have gen : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg}
      {P : CAssn T Γ} {φ : Fx} (g ε : 𝓔.E Γ), (∀ π, 𝓔.pred π g → φ.has π) →
      CEffReg Es L r P (φ.both (𝓔.fx ε)) → CEffReg Es L r P (𝓔.fx (𝓔.seq g ε)) :=
    fun g ε hg h => h.subEff (𝓔.fx_gen g ε hg fun _ hπ => 𝓔.has_fx.2 hπ)
  have hfr : ∀ f, Sg.fresh f → (Sg.sp f).Valid True := fun f hf a b h hh g w hj => by
    obtain ⟨O, h1, h2, h3⟩ := hSg f a b h hh g w hj
    refine ⟨O, h1, h2, fun o ho => ?_⟩
    obtain ⟨B, x, h', w', e1, e2, e3, e4, e5, e6⟩ := h3 o ho
    exact ⟨B, x, h', w', e1, e2, e3, e4, e5, fun _ => e6 hf⟩
  refine CDerOn.induction_step (motive := fun j => j.SemInRunsSeg 𝒮 E Es) (fun c b j hc hs => ?_) h
  have hb : c = .eqEffectReg ∨ c = .eqEffectLab → b = false := by
    rintro (rfl | rfl) <;> cases b <;> first | rfl | exact absurd hc hEE.1 | exact absurd hc hEE.2
  replace hs := hs.mono fun _ hj => hj.2
  have hsafe : j.TySafeIn 𝒮 := by
    by_cases hro : c = .roInv
    · subst hro
      cases hs with
      | roInv ih hro F' F hlf δ => exact hRo _ hc .part ih.1 ih.2 hro (fun _ => hlf) (𝓔.fx δ)
    by_cases hee : c = .eqEffectReg
    · subst hee
      cases hs with
      | eqEffectReg _ ih _ _ => exact ih.1
    by_cases hee' : c = .eqEffectLab
    · subst hee'
      cases hs with
      | eqEffectLab _ ih hM _ _ =>
        exact SafeRel.ValidLab.sub ih.1 fun γ e => (LTyR.at_eq_of_set_eq hM γ e).superset
    by_cases hrt : c = .roInvTot
    · subst hrt
      cases hs with
      | roInvTot ih hro hlf F' F δ =>
        exact hRoT _ hc ih.1 ih.2 hro (fun e => Mode.noConfusion e) (𝓔.fx δ)
    exact CStep.safeIn 𝒮 hro hrt hee hee' (fun _ hj => hj.tySafe) hs
  cases hs with
  | stoup _ => exact ⟨hsafe, CEffLab.stoup _⟩
  | fst _ ih => exact ⟨hsafe, CEffLab.fst ih.2⟩
  | snd _ ih => exact ⟨hsafe, CEffLab.snd ih.2⟩
  | pair _ ih ih' => exact ⟨hsafe, CEffLab.pair ih.2 ih'.2⟩
  | top _ => exact ⟨hsafe, CEffLab.top⟩
  | lam _ ih => exact ⟨hsafe, CEffLab.lam ih.2⟩
  | fix ih ih' => exact ⟨hsafe, CEffLab.fix hW1 ih.2 ih'.2⟩
  | sletLab _ ih ih' => exact ⟨hsafe, CEffLab.slet hW1 ih.2 ih'.2⟩
  | subLab _ ih hM => exact ⟨hsafe, CEffLab.sub ih.2 hM.sound.1 hM.sound.2⟩
  | narrowLab _ ih hL' => exact ⟨hsafe, CEffLab.narrow ih.2 hL'.sound.1 hL'.sound.2⟩
  | meet _ ih ih' => exact ⟨hsafe, CEffLab.meet ih.2 ih'.2⟩
  | frameLab _ ih F => exact ⟨hsafe, CEffLab.frame hW1 hL ih.2 F⟩
  | exLab _ ih => exact ⟨hsafe, CEffLab.ex hE hW1 ih.2⟩
  | app _ ih v hφ => exact ⟨hsafe, (CEffReg.app ih.2 v).subEff hφ⟩
  | let_ _ ih => exact ⟨hsafe, CEffReg.let_ (ih.2.subEff (𝓔.fx_wk _))⟩
  | letpair _ ih =>
    exact ⟨hsafe, CEffReg.letpair (ih.2.subEff ((𝓔.fx_wk _).trans (𝓔.fx_wk _)))⟩
  | case _ ih ih' =>
    exact ⟨hsafe, (CEffReg.case
      (ih.2.subEff ((𝓔.fx_wk _).trans (Fx.both_le_left _ _)))
      (ih'.2.subEff ((𝓔.fx_wk _).trans (Fx.both_le_right _ _)))).subEff (𝓔.fx_join _ _)⟩
  | abort _ v => exact ⟨hsafe, CEffReg.abort v⟩
  | sletReg _ ih ih' => exact ⟨hsafe, CEffReg.slet hW1 ih.2 ih'.2⟩
  | conseq _ ih hP => exact ⟨hsafe, ih.2.conseq hP⟩
  | narrowReg _ ih hL' => exact ⟨hsafe, ih.2.narrow hL'.sound.1 hL'.sound.2⟩
  | or _ ih ih' => exact ⟨hsafe, ih.2.or ih'.2⟩
  | bot _ => exact ⟨hsafe, CEffReg.bot⟩
  | frameReg _ ih F => exact ⟨hsafe, ih.2.frame hW1 hL F⟩
  | exReg _ ih => exact ⟨hsafe, CEffReg.ex hE hW1 (ih.2.subEff (𝓔.fx_wk _))⟩
  | op _ _ v e _ hex ih =>
    exact ⟨hsafe, (CEffReg.op hW1 hL hI _ (hSg _) v e (g := 𝓔.fx (𝓔.act _ v.lg))
      (fun π hπ γ h hh D hD hhD => hG.act _ v.lg π (𝓔.has_fx.1 hπ) _ _ h hh D
        (supports_mono hD (supports_act v.lg γ)) hhD)
      ((ih.2.conseq (Spec.lift_post_entails hex)).subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
  | opFresh _ _ v e hf _ hex ih =>
    exact ⟨hsafe, (CEffReg.opFresh hW1 hL hI _ (hfr _ hf) v e (g := 𝓔.fx (𝓔.act _ v.lg))
      (fun π hπ γ h hh D hD hhD => hG.act _ v.lg π (𝓔.has_fx.1 hπ) _ _ h hh D
        (supports_mono hD (supports_act v.lg γ)) hhD)
      ((ih.2.conseq (Spec.lift_post_entails_fresh hex)).subEff (𝓔.fx_wk _))).subEff
      (𝓔.fx_seq _ _)⟩
  | observe _ e hf _ ih =>
    exact ⟨hsafe, (CEffReg.observe hW1 hL e hf (g := 𝓔.fx 𝓔.observe)
      (fun π hπ γ hne h hh D hD hhD => hG.observe π (𝓔.has_fx.1 hπ) _ (hf γ hne) _ h hh D
        (supports_mono hD (supports_observe _ γ)) hhD)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
  | fork hΦ hent hP ih ih' =>
    exact ⟨hsafe,
      (CEffReg.fork hW1 hP (ih.2.conseq (hΦ.and_ceil_entails hent))
        (ih'.2.subEff (𝓔.fx_wk _))).subEff
        (𝓔.fx_gen _ _ (𝓔.pred_fork) fun π hπ =>
          Fx.has_both.2 ⟨𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).1, 𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).2⟩)⟩
  | join _ => exact ⟨hsafe, gen _ _ (fun π hπ => (𝓔.not_joinT π _ hπ).elim) CEffReg.none⟩
  | detach _ he ih =>
    exact ⟨hsafe, gen _ _ (fun π => 𝓔.pred_detach π _) (CEffReg.detach hW1 he ih.2)⟩
  | newlock _ hR _ ih =>
    exact ⟨hsafe, gen _ _ 𝓔.pred_newlock (CEffReg.newlock hW1 hR (ih.2.subEff (𝓔.fx_wk _)))⟩
  | acquire _ _ _ =>
    exact ⟨hsafe, gen _ _ (fun π hπ => (𝓔.not_acquire π _ hπ).elim) CEffReg.none⟩
  | acquire1 _ _ _ =>
    exact ⟨hsafe, gen _ _ (fun π hπ => (hA1 _ hc π _ hπ).elim) CEffReg.none⟩
  | release _ _ ih =>
    exact ⟨hsafe, gen _ _ (fun π => 𝓔.pred_release π _) (CEffReg.release hW1 ih.2)⟩
  | destroy _ ih =>
    exact ⟨hsafe, gen _ _ (fun π => 𝓔.pred_destroy π _) (CEffReg.destroy hW1 ih.2)⟩
  | subEffectReg _ ih hle => exact ⟨hsafe, ih.2.subEff (𝓔.fx_le hle)⟩
  | thenReg _ ih δ => exact ⟨hsafe, (ih.2.then_ (𝓔.fx δ)).subEff (𝓔.fx_seq _ _)⟩
  | thenLab _ ih δ => exact ⟨hsafe, ih.2.then_ (𝓔.fx δ)⟩
  | roInv ih hro _ _ _ δ =>
    exact ⟨hsafe, (ih.2.roInv hW1 hL hro (𝓔.fx δ)).subEff (𝓔.fx_seq _ _)⟩
  | roInvTot ih hro _ _ _ δ =>
    exact ⟨hsafe, (ih.2.roInv hW1 hL hro (𝓔.fx δ)).subEff (𝓔.fx_seq _ _)⟩
  | fixTotal ρ hρ _ ih ih' => exact ⟨hsafe, CEffLab.fixTotal hE hW1 ρ hρ ih.2 ih'.2⟩
  | forgetLab ih => exact ⟨hsafe, ih.2⟩
  | forgetReg ih => exact ⟨hsafe, ih.2⟩
  | forkTotal hΦ hent hP _ ih ih' =>
    exact ⟨hsafe,
      (CEffReg.forkObs hW1 hP (ih.2.conseq (hΦ.and_ceil_entails hent))
        (ih'.2.subEff (𝓔.fx_wk _))).subEff
        (𝓔.fx_gen _ _ (𝓔.pred_fork) fun π hπ =>
          Fx.has_both.2 ⟨𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).1, 𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).2⟩)⟩
  | joinTotal _ _ =>
    exact ⟨hsafe, gen _ _ (fun π hπ => (𝓔.not_joinT π _ hπ).elim) CEffReg.none⟩
  | eqEffectReg _ _ ihe ih' =>
    obtain rfl := hb (.inl rfl)
    exact ⟨hsafe, CEffReg.of_eq_runs hW1 (hK (.inl hc)) ihe ih'.2⟩
  | eqEffectLab _ _ _ ihe ih' =>
    obtain rfl := hb (.inr rfl)
    exact ⟨hsafe, CEffLab.of_eq_runs hW1 (hK (.inr hc)) ihe ih'.2⟩
  | reflReg ih =>
    exact SSA.SC.CEqRegRuns.refl hW1 (h𝒮 _ ih.1)
  | symmReg ih =>
    exact SSA.SC.CEqRegRuns.symm ih
  | transReg ih ih' =>
    exact SSA.SC.CEqRegRuns.trans ih ih'
  | eqConseq ih hP =>
    exact SSA.SC.CEqRegRuns.conseq ih hP
  | eqNarrowReg ih hL =>
    exact SSA.SC.CEqRegRuns.narrow ih hL.sound.1
  | eqOr ih ih' =>
    exact SSA.SC.CEqRegRuns.or ih ih'
  | eqEx ih =>
    exact SSA.SC.CEqRegRuns.ex ih
  | eqBot =>
    exact SSA.SC.CEqRegRuns.bot
  | eqFrameReg ih F =>
    exact SSA.SC.CEqRegRuns.frame hW1 ih F
  | effReg ih hL =>
    exact SSA.SC.CEqRegRuns.narrow ih fun γ e => (LTyR.at_eq_of_set_eq hL γ e).subset
  | reflLab ih =>
    exact SSA.SC.CEqLabRuns.refl hW1 (h𝒮 _ ih.1)
  | symmLab ih =>
    exact SSA.SC.CEqLabRuns.symm ih
  | transLab ih ih' =>
    exact SSA.SC.CEqLabRuns.trans ih ih'
  | eqSubLab ih hM =>
    exact SSA.SC.CEqLabRuns.sub ih hM.sound.1
  | eqNarrowLab ih hL =>
    exact SSA.SC.CEqLabRuns.narrow ih hL.sound.1
  | eqFrameLab ih F =>
    exact SSA.SC.CEqLabRuns.frame hW1 ih F
  | effLab ih hL hM =>
    exact SSA.SC.CEqLabRuns.sub (SSA.SC.CEqLabRuns.narrow ih fun γ e => (LTyR.at_eq_of_set_eq hL γ e).subset)
      fun γ e => (LTyR.at_eq_of_set_eq hM γ e).superset
  | eqMeet ih ih' =>
    exact SSA.SC.CEqLabRuns.meet ih ih'
  | eqExLab ih =>
    exact SSA.SC.CEqLabRuns.exLab ih
  | congFst ih =>
    exact SSA.SC.CEqLabRuns.fst ih
  | congSnd ih =>
    exact SSA.SC.CEqLabRuns.snd ih
  | congPair ih ih' =>
    exact SSA.SC.CEqLabRuns.pair ih ih'
  | congLam φ ih =>
    exact SSA.SC.CEqLabRuns.lam φ ih
  | congFix ih ih' =>
    exact SSA.SC.CEqLabRuns.fix ih ih'
  | congSletLab ih ih' =>
    exact SSA.SC.CEqLabRuns.slet ih ih'
  | congApp ih v =>
    exact SSA.SC.CEqRegRuns.app ih v
  | congLet ih =>
    exact SSA.SC.CEqRegRuns.let_ ih
  | congLetpair ih =>
    exact SSA.SC.CEqRegRuns.letpair ih
  | congOp _ v e _ hex ih =>
    exact SSA.SC.CEqRegRuns.op hE hW1 hI hL _ (hSg _) v e (ih.conseq (Spec.lift_post_entails hex))
  | congOpFresh _ v e hf _ hex ih =>
    exact SSA.SC.CEqRegRuns.opFresh hE hW1 hI hL _ (hfr _ hf) v e
      (ih.conseq (Spec.lift_post_entails_fresh hex))
  | congCase ih ih' =>
    exact SSA.SC.CEqRegRuns.case ih ih'
  | congSletReg ih ih' =>
    exact SSA.SC.CEqRegRuns.slet ih ih'
  | andBeta1 ih _ =>
    exact SSA.SC.CEqLabRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ => CTm.den_fst_pair _ _ γ
  | andBeta2 ih _ =>
    exact SSA.SC.CEqLabRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ => CTm.den_snd_pair _ _ γ
  | andEta ih _ =>
    exact SSA.SC.CEqLabRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ => CTm.den_pair_eta _ γ
  | topEta ih _ =>
    exact SSA.SC.CEqLabRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ => CTm.den_top_eta _ .top γ
  | arrEta ih _ =>
    exact SSA.SC.CEqLabRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ => CTm.den_lam_eta _ γ
  | stoupBetaLab ih _ =>
    exact SSA.SC.CEqLabRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ => CTm.den_slet_beta _ _ γ
  | @arrBeta _ _ _ _ _ _ _ _ _ r v ih _ =>
    exact SSA.SC.CEqRegRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ _ => CTm.den_app_lam r v γ
  | @letBeta _ _ _ _ _ _ _ _ _ r v ih _ =>
    exact SSA.SC.CEqRegRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ _ => CTm.den_let_beta r v γ
  | @prodBeta _ _ _ _ _ _ _ _ _ _ r v w ih _ =>
    exact SSA.SC.CEqRegRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ _ => CTm.den_pair_beta r v w γ
  | @prodEta _ _ _ _ _ _ _ _ _ _ r v ih _ =>
    exact SSA.SC.CEqRegRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ _ => CTm.den_letpair_eta r v γ
  | @sumBetaL _ _ _ _ _ _ _ _ _ _ v r₁ r₂ ih _ =>
    exact SSA.SC.CEqRegRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ _ => CTm.den_case_inl v r₁ r₂ γ
  | @sumBetaR _ _ _ _ _ _ _ _ _ _ v r₁ r₂ ih _ =>
    exact SSA.SC.CEqRegRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ _ => CTm.den_case_inr v r₁ r₂ γ
  | @sumEta _ _ _ _ _ _ _ _ _ _ v r ih _ =>
    exact SSA.SC.CEqRegRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ _ => CTm.den_case_eta v r γ
  | @stoupBetaReg _ _ _ _ _ _ _ _ _ t r ih _ =>
    exact SSA.SC.CEqRegRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ _ => CTm.den_slet_beta t r γ
  | @zeroEta _ _ _ _ _ _ _ _ r r' u ih _ =>
    exact SSA.SC.CEqRegRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ _ => CTm.den_zero_eta u r r' γ
  | rewrite r hvw ih _ =>
    exact SSA.SC.CEqRegRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ hne => CTm.den_rewrite r (hvw γ hne)
  | fixBeta ih _ =>
    exact SSA.SC.CEqLabRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ => CTm.den_fix_beta _ _ γ
  | fixNat ih _ =>
    exact SSA.SC.CEqLabRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ => CTm.den_fix_nat _ _ _ γ
  | fixDiag ih _ =>
    exact SSA.SC.CEqLabRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ => CTm.den_fix_diag _ _ γ
  | fixUnique ρ hρ hwf ihs iht ih =>
    exact SSA.SC.CEqLabRuns.fixUnique hW1 ρ hρ hwf (h𝒮 _ ihs.1) (h𝒮 _ iht.1) ih
  | fixUnif hp ihs iht iht' ihh ih =>
    exact SSA.SC.CEqLabRuns.fixUnif hW1 (hU _ hc) hp (h𝒮 _ ihs.1) (h𝒮 _ iht.1) (h𝒮 _ iht'.1) (h𝒮 _ ihh.1)
      ih
  | fixUnifN hp hk ihs iht iht' ihh ih =>
    exact SSA.SC.CEqLabRuns.fixUnifN hW1 (hUN _ hc) hp hk (h𝒮 _ ihs.1) (h𝒮 _ iht.1) (h𝒮 _ iht'.1)
      (h𝒮 _ ihh.1) ih
  | det ih hnb ih' hdet hnb' ihe =>
    exact hDet _ hc (h𝒮 _ ih.1) ih.2 (𝓔.has_fx.2 hnb) (h𝒮 _ ih'.1) ih'.2 (𝓔.has_fx.2 hdet)
      (𝓔.has_fx.2 hnb')
      ihe
  | congObserve e hfun hobs ih =>
    exact SSA.SC.CEqRegRuns.observe hE hW1 hI hL e hfun hobs ih
  | ghostAssnObserve r hPP' ih =>
    obtain rfl := Assn.ext hPP'
    exact SSA.SC.CEqRegRuns.refl hW1 (h𝒮 _ ih.1)
  | congFork hΦ hent hP ih ih' =>
    exact SSA.SC.CEqRegRuns.fork hE hW1 hI hL hP (ih.conseq (hΦ.and_ceil_entails hent)) ih'
  | congJoin ih =>
    exact SSA.SC.CEqRegRuns.join hE hW1 hI hL ih
  | congDetach he ih =>
    exact SSA.SC.CEqRegRuns.detach hE hW1 hI hL he ih
  | congNewlock hR ih =>
    exact SSA.SC.CEqRegRuns.newlock hE hW1 hI hL hR ih
  | congAcquire ih =>
    exact SSA.SC.CEqRegRuns.acquire hE hW1 hI hL ih
  | congRelease ih =>
    exact SSA.SC.CEqRegRuns.release hE hW1 hI hL ih
  | congDestroy ih =>
    exact SSA.SC.CEqRegRuns.destroy hE hW1 hI hL ih
  | law hl ihT ih ih' =>
    exact hLaw _ hc (hl.mono fun j hj => (ihT j hj).validRunsSeg h𝒮) (h𝒮 _ ih.1) (h𝒮 _ ih'.1)

theorem CDerOn.proof_sound_runsSeg (E : Bool → SSA.SC.EqSemRuns T) {Es : EffSem I} {R : Bool → CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.Sat (E b) Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : ∀ b, R b .det → (E b).DetSound Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SemRunsSeg E Es :=
  (Vff77e904.Ref.CJudg.semInRunsSeg_scRuns hE hI hW1 hL hSg).1
    (CDerOn.proof_soundIn_runsSeg (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) E hE hI hW1 hL hSg hG hA1 hLaw hK hEE hDet
      hU hUN
      (fun _ _ μ => by
        cases μ with
        | part => exact scRuns_roInvAt hW1 hL _
        | tot => exact SafeRel.RoInv.toAt (scTot_roInv hW1) _)
    (fun _ _ => SafeRel.RoInv.toAt (scTot_roInv hW1) _)
      (Vff77e904.Ref.scRunsSafety_toRuns hE hI hW1 hL hSg) h)

theorem CDerOn.proof_valid_runsSeg {Es : EffSem I} {R : Bool → CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.ValidRunsSeg Es :=
  (CDerOn.proof_sound_runsSeg (fun _ => SSA.SC.EqSemRuns.ofValid T hE hI hW1 hL) hE hI hW1 hL hSg hG hA1
    (fun b _ => Vff77e904.SC.EqSemRuns.ofValid_sat hE hI hW1 hL Es b) (fun h => (h.elim (hR _) (hR' _)).elim)
    ⟨hR _, hR' _⟩ (fun _ _ => SSA.SC.EqSemRuns.ofValid_detSound hE hI hW1 hL Es)
    (fun _ _ => SSA.SC.EqSemRuns.ofValid_unif hE hI hW1 hL)
    (fun _ _ => SSA.SC.EqSemRuns.Unif.unifN (SSA.SC.EqSemRuns.ofValid_unif hE hI hW1 hL)) h).validRunsSeg

end SSA.V029ee33c.Ref
