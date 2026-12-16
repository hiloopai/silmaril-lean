module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Sound.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Sound.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T}

theorem CJudgD16.Sem.proof_valid {E : Bool → EqSemD16 T} {Es : EffSemD16 I} {j : CJudgD16 T 𝓔} (h : j.Sem E Es) :
    j.Valid Es := by
  cases j with
  | reg => exact h
  | lab => exact h
  | eqReg b L r r' P => exact ⟨⟨CEqRegD16.left (E := E b) h, CEqRegD16.right (E := E b) h⟩, trivial⟩
  | eqLab b L t t' M => exact ⟨⟨CEqLabD16.left (E := E b) h, CEqLabD16.right (E := E b) h⟩, trivial⟩

variable {Sg : SpecsD16 I} {Ax : CAxD16 T}

theorem CDerOnD16.proof_sound (E : Bool → EqSemD16 T) {Es : EffSemD16 I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGensD16 Es Sg 𝓔)
    (hLaw : ∀ b, R b .law → (E b).Sat Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, R b .det → (E b).DetSound Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) : j.Sem E Es := by
  -- the effect of a generator `g` before a continuation
  have gen : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg}
      {P : CAssnD16 T Γ} {φ : Fx} (g ε : 𝓔.E Γ), (∀ π, 𝓔.pred π g → φ.has π) →
      CEffRegD16 Es L r P (φ.both (𝓔.fx ε)) → CEffRegD16 Es L r P (𝓔.fx (𝓔.seq g ε)) :=
    fun g ε hg h => h.subEff (𝓔.fx_gen g ε hg fun _ hπ => 𝓔.has_fx.2 hπ)
  -- the specification of a fresh action
  have hfr : ∀ f, Sg.fresh f → (Sg.sp f).Valid True := fun f hf a b h hh g w hj => by
    obtain ⟨O, h1, h2, h3⟩ := hSg f a b h hh g w hj
    refine ⟨O, h1, h2, fun o ho => ?_⟩
    obtain ⟨B, x, h', w', e1, e2, e3, e4, e5, e6⟩ := h3 o ho
    exact ⟨B, x, h', w', e1, e2, e3, e4, e5, fun _ => e6 hf⟩
  induction h with
  | stoup _ μ =>
    refine ⟨?_, CEffLabD16.stoup _⟩
    cases μ with
    | part => exact CValidLabD16.stoup _
    | tot => exact CValidLabTD16.stoup _
  | fst _ μ _ ih =>
    refine ⟨?_, CEffLabD16.fst ih.2⟩
    cases μ with
    | part => exact CValidLabD16.fst ih.1
    | tot => exact CValidLabTD16.fst ih.1
  | snd _ μ _ ih =>
    refine ⟨?_, CEffLabD16.snd ih.2⟩
    cases μ with
    | part => exact CValidLabD16.snd ih.1
    | tot => exact CValidLabTD16.snd ih.1
  | pair _ μ _ _ ih ih' =>
    refine ⟨?_, CEffLabD16.pair ih.2 ih'.2⟩
    cases μ with
    | part => exact CValidLabD16.pair ih.1 ih'.1
    | tot => exact CValidLabTD16.pair ih.1 ih'.1
  | top _ μ =>
    refine ⟨?_, CEffLabD16.top⟩
    cases μ with
    | part => exact CValidLabD16.top
    | tot => exact CValidLabTD16.top
  | lam _ μ _ ih =>
    refine ⟨?_, CEffLabD16.lam ih.2⟩
    cases μ with
    | part => exact CValidLabD16.lam _ ih.1
    | tot => exact CValidLabTD16.lam _ ih.1
  | fix _ _ _ ih ih' => exact ⟨CValidLabD16.fix hE hW1 ih.1 ih'.1, CEffLabD16.fix hW1 ih.2 ih'.2⟩
  | sletLab _ μ _ _ ih ih' =>
    refine ⟨?_, CEffLabD16.slet hW1 ih.2 ih'.2⟩
    cases μ with
    | part => exact CValidLabD16.slet hE hW1 ih.1 ih'.1
    | tot => exact CValidLabTD16.slet hE hW1 ih.1 ih'.1
  | subLab _ μ _ hM ih =>
    refine ⟨?_, CEffLabD16.sub ih.2 hM.sound.1 hM.sound.2⟩
    cases μ with
    | part => exact CValidLabD16.sub ih.1 hM.sound.1
    | tot => exact CValidLabTD16.sub ih.1 hM.sound.1
  | narrowLab _ μ _ hL' ih =>
    refine ⟨?_, CEffLabD16.narrow ih.2 hL'.sound.1 hL'.sound.2⟩
    cases μ with
    | part => exact CValidLabD16.narrow ih.1 hL'.sound.1
    | tot => exact CValidLabTD16.narrow ih.1 hL'.sound.1
  | meet _ μ _ _ ih ih' =>
    refine ⟨?_, CEffLabD16.meet ih.2 ih'.2⟩
    cases μ with
    | part => exact CValidLabD16.meet ih.1 ih'.1
    | tot => exact CValidLabTD16.meet ih.1 ih'.1
  | frameLab _ μ _ F ih =>
    refine ⟨?_, CEffLabD16.frame hW1 hL ih.2 F⟩
    cases μ with
    | part => exact CValidLabD16.frame hW1 ih.1 F
    | tot => exact CValidLabTD16.frame hW1 ih.1 F
  | exLab _ μ _ ih =>
    refine ⟨?_, CEffLabD16.ex hE hW1 ih.2⟩
    cases μ with
    | part => exact CValidLabD16.ex hE hW1 ih.1
    | tot => exact CValidLabTD16.ex hE hW1 ih.1
  | app _ μ _ v hφ ih =>
    refine ⟨?_, (CEffRegD16.app ih.2 v).subEff hφ⟩
    cases μ with
    | part => exact CValidRegD16.app ih.1 v
    | tot => exact CValidRegTD16.app ih.1 v
  | let_ _ μ _ ih =>
    refine ⟨?_, CEffRegD16.let_ (ih.2.subEff (𝓔.fx_wk _))⟩
    cases μ with
    | part => exact CValidRegD16.let_ ih.1
    | tot => exact CValidRegTD16.let_ ih.1
  | letpair _ μ _ ih =>
    refine ⟨?_, CEffRegD16.letpair (ih.2.subEff ((𝓔.fx_wk _).trans (𝓔.fx_wk _)))⟩
    cases μ with
    | part => exact CValidRegD16.letpair ih.1
    | tot => exact CValidRegTD16.letpair ih.1
  | case _ μ _ _ ih ih' =>
    refine ⟨?_, (CEffRegD16.case
      (ih.2.subEff ((𝓔.fx_wk _).trans (Fx.both_le_left _ _)))
      (ih'.2.subEff ((𝓔.fx_wk _).trans (Fx.both_le_right _ _)))).subEff (𝓔.fx_join _ _)⟩
    cases μ with
    | part => exact CValidRegD16.case ih.1 ih'.1
    | tot => exact CValidRegTD16.case ih.1 ih'.1
  | abort _ μ v =>
    refine ⟨?_, CEffRegD16.abort v⟩
    cases μ with
    | part => exact CValidRegD16.abort v
    | tot => exact CValidRegTD16.abort v
  | sletReg _ μ _ _ ih ih' =>
    refine ⟨?_, CEffRegD16.slet hW1 ih.2 ih'.2⟩
    cases μ with
    | part => exact CValidRegD16.slet hE hW1 ih.1 ih'.1
    | tot => exact CValidRegTD16.slet hE hW1 ih.1 ih'.1
  | conseq _ μ _ hP ih =>
    refine ⟨?_, ih.2.conseq hP⟩
    cases μ with
    | part => exact CValidRegD16.conseq ih.1 hP
    | tot => exact CValidRegTD16.conseq ih.1 hP
  | narrowReg _ μ _ hL' ih =>
    refine ⟨?_, ih.2.narrow hL'.sound.1 hL'.sound.2⟩
    cases μ with
    | part => exact CValidRegD16.narrow ih.1 hL'.sound.1
    | tot => exact CValidRegTD16.narrow ih.1 hL'.sound.1
  | or _ μ _ _ ih ih' =>
    refine ⟨?_, ih.2.or ih'.2⟩
    cases μ with
    | part => exact CValidRegD16.or ih.1 ih'.1
    | tot => exact CValidRegTD16.or ih.1 ih'.1
  | bot _ μ =>
    refine ⟨?_, CEffRegD16.bot⟩
    cases μ with
    | part => exact CValidRegD16.bot
    | tot => exact CValidRegTD16.bot
  | frameReg _ μ _ F ih =>
    refine ⟨?_, ih.2.frame hW1 hL F⟩
    cases μ with
    | part => exact CValidRegD16.frame hW1 ih.1 F
    | tot => exact CValidRegTD16.frame hW1 ih.1 F
  | exReg _ μ _ ih =>
    refine ⟨?_, CEffRegD16.ex hE hW1 (ih.2.subEff (𝓔.fx_wk _))⟩
    cases μ with
    | part => exact CValidRegD16.ex hE hW1 ih.1
    | tot => exact CValidRegTD16.ex hE hW1 ih.1
  | op _ μ v e _ ih =>
    refine ⟨?_, (CEffRegD16.op hW1 hL hI _ (hSg _) v e (g := 𝓔.fx (𝓔.act _ v))
      (fun π hπ γ h hh D hD hhD => hG.act _ v π (𝓔.has_fx.1 hπ) _ _ h hh D
        (supports_mono hD (supports_actD16 v γ)) hhD)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
    cases μ with
    | part => exact CValidRegD16.op hE hW1 hI hL _ (hSg _) v e ih.1
    | tot => exact CValidRegTD16.op hE hW1 hI hL _ (hSg _) v e ih.1
  | opFresh _ μ v e hf _ ih =>
    refine ⟨?_, (CEffRegD16.opFresh hW1 hL hI _ (hfr _ hf) v e (g := 𝓔.fx (𝓔.act _ v))
      (fun π hπ γ h hh D hD hhD => hG.act _ v π (𝓔.has_fx.1 hπ) _ _ h hh D
        (supports_mono hD (supports_actD16 v γ)) hhD)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
    cases μ with
    | part => exact CValidRegD16.opFresh hE hW1 hI hL _ (hfr _ hf) v e ih.1
    | tot => exact CValidRegTD16.opFresh hE hW1 hI hL _ (hfr _ hf) v e ih.1
  | observe _ μ e hf _ ih =>
    refine ⟨?_, (CEffRegD16.observe hW1 hL e hf (g := 𝓔.fx 𝓔.observe)
      (fun π hπ γ hne h hh D hD hhD => hG.observe π (𝓔.has_fx.1 hπ) _ (hf γ hne) _ h hh D
        (supports_mono hD (supports_observeD16 _ γ)) hhD)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
    cases μ with
    | part => exact CValidRegD16.observe hE hW1 e hf ih.1
    | tot => exact CValidRegTD16.observe hE hW1 e hf ih.1
  | fork _ hΦ hent hP _ _ ih ih' =>
    exact ⟨CValidRegD16.fork hW1 hP (ih.1.conseq (hΦ.and_ceil_entails hent)) ih'.1,
      (CEffRegD16.fork hW1 hP (ih.2.conseq (hΦ.and_ceil_entails hent))
        (ih'.2.subEff (𝓔.fx_wk _))).subEff
        (𝓔.fx_gen _ _ (𝓔.pred_fork) fun π hπ =>
          Fx.has_both.2 ⟨𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).1, 𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).2⟩)⟩
  | join _ _ ih =>
    exact ⟨CValidRegD16.join hW1 ih.1, gen _ _ (fun π hπ => (𝓔.not_joinT π _ hπ).elim) CEffRegD16.none⟩
  | detach _ μ he _ ih =>
    refine ⟨?_, gen _ _ (fun π => 𝓔.pred_detach π _) (CEffRegD16.detach hW1 he ih.2)⟩
    cases μ with
    | part => exact CValidRegD16.detach hW1 he ih.1
    | tot => exact CValidRegTD16.detach hW1 he ih.1
  | newlock _ μ hR hH _ ih =>
    refine ⟨?_, gen _ _ 𝓔.pred_newlock (CEffRegD16.newlock hW1 hR (ih.2.subEff (𝓔.fx_wk _)))⟩
    cases μ with
    | part => exact CValidRegD16.newlock hW1 hR ih.1
    | tot => exact CValidRegTD16.newlock hW1 hR (hH rfl) ih.1
  | acquire _ μ hb _ ih =>
    refine ⟨?_, gen _ _ (fun π hπ => (𝓔.not_acquire π _ hπ).elim) CEffRegD16.none⟩
    cases μ with
    | part => exact CValidRegD16.acquire hW1 ih.1
    | tot => exact CValidRegTD16.acquire hW1 (hb rfl) ih.1
  | acquire1 _ μ hb _ ih =>
    refine ⟨?_, gen _ _ (fun π hπ => (𝓔.not_acquire1 π _ hπ).elim) CEffRegD16.none⟩
    cases μ with
    | part => exact CValidRegD16.acquire hW1 ih.1
    | tot => exact CValidRegTD16.acquire hW1 (hb rfl) ih.1
  | release _ μ hH _ ih =>
    refine ⟨?_, gen _ _ (fun π => 𝓔.pred_release π _) (CEffRegD16.release hW1 ih.2)⟩
    cases μ with
    | part => exact CValidRegD16.release hW1 ih.1
    | tot => exact CValidRegTD16.release hW1 (hH rfl) ih.1
  | destroy _ μ _ ih =>
    refine ⟨?_, gen _ _ (fun π => 𝓔.pred_destroy π _) (CEffRegD16.destroy hW1 ih.2)⟩
    cases μ with
    | part => exact CValidRegD16.destroy hW1 ih.1
    | tot => exact CValidRegTD16.destroy hW1 ih.1
  | subEffectReg _ μ _ hle ih =>
    refine ⟨?_, ih.2.subEff (𝓔.fx_le hle)⟩
    cases μ with
    | part => exact ih.1
    | tot => exact ih.1
  | thenReg _ μ _ δ ih =>
    refine ⟨?_, (ih.2.then_ (𝓔.fx δ)).subEff (𝓔.fx_seq _ _)⟩
    cases μ with
    | part => exact CValidRegD16.then_ ih.1 _
    | tot => exact CValidRegTD16.then_ ih.1 _
  | thenLab _ μ _ δ ih =>
    refine ⟨?_, ih.2.then_ (𝓔.fx δ)⟩
    cases μ with
    | part => exact CValidLabD16.then_ ih.1 (𝓔.fx δ)
    | tot => exact CValidLabTD16.then_ ih.1 (𝓔.fx δ)
  | roInv _ μ _ hro F' F δ ih =>
    refine ⟨?_, (ih.2.roInv hW1 hL hro (𝓔.fx δ)).subEff (𝓔.fx_seq _ _)⟩
    cases μ with
    | part => exact CValidRegD16.roInv hW1 ih.1 ih.2 hro (𝓔.fx δ)
    | tot => exact CValidRegTD16.roInv hW1 ih.1 ih.2 hro (𝓔.fx δ)
  | fixTotal _ ρ hρ hwf _ _ ih ih' =>
    exact ⟨CValidLabTD16.fix hE hW1 ρ hρ hwf ih.1 ih'.1, CEffLabD16.fixTotal hE hW1 ρ hρ ih.2 ih'.2⟩
  | forgetLab _ _ ih => exact ⟨CValidLabTD16.forget ih.1, ih.2⟩
  | forgetReg _ _ ih => exact ⟨CValidRegTD16.forget ih.1, ih.2⟩
  | forkTotal _ hΦ hent hP hH _ _ ih ih' =>
    exact ⟨CValidRegTD16.fork hW1 hP hH (ih.1.conseq (hΦ.and_ceil_entails hent)) ih'.1,
      (CEffRegD16.forkObs hW1 hP (ih.2.conseq (hΦ.and_ceil_entails hent))
        (ih'.2.subEff (𝓔.fx_wk _))).subEff
        (𝓔.fx_gen _ _ (𝓔.pred_fork) fun π hπ =>
          Fx.has_both.2 ⟨𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).1, 𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).2⟩)⟩
  | joinTotal _ hb _ ih =>
    exact ⟨CValidRegTD16.join hW1 hb ih.1,
      gen _ _ (fun π hπ => (𝓔.not_joinT π _ hπ).elim) CEffRegD16.none⟩
  | eqEffectReg hc μ _ _ _ ih ihe ih' =>
    refine ⟨?_, CEffRegD16.of_eq hW1 (hK (.inl hc)) ihe ih'.2⟩
    cases μ with
    | part => exact ih.1
    | tot => exact ih.1
  | eqEffectLab hc μ _ hM _ _ ih ihe ih' =>
    refine ⟨?_, CEffLabD16.of_eq hW1 (hK (.inr hc)) ihe ih'.2⟩
    cases μ with
    | part => exact CValidLabD16.sub ih.1 fun γ e => (LTyRD16.at_eq_of_set_eq hM γ e).superset
    | tot => exact CValidLabTD16.sub ih.1 fun γ e => (LTyRD16.at_eq_of_set_eq hM γ e).superset
  | reflReg _ _ ih => exact CEqRegD16.refl hE hW1 ih.1
  | symmReg _ _ ih => exact CEqRegD16.symm ih
  | transReg _ _ _ ih ih' => exact CEqRegD16.trans ih ih'
  | eqConseq _ _ hP ih => exact CEqRegD16.conseq ih hP
  | eqNarrowReg _ _ hL ih => exact CEqRegD16.narrow ih hL.sound.1
  | eqOr _ _ _ ih ih' => exact CEqRegD16.or ih ih'
  | eqEx _ _ ih => exact CEqRegD16.ex ih
  | eqBot _ => exact CEqRegD16.bot
  | eqFrameReg _ _ F ih => exact CEqRegD16.frame hW1 ih F
  | effReg _ _ hL ih =>
    exact CEqRegD16.narrow ih fun γ e => (LTyRD16.at_eq_of_set_eq hL γ e).subset
  | reflLab _ _ ih => exact CEqLabD16.refl hE hW1 ih.1
  | symmLab _ _ ih => exact CEqLabD16.symm ih
  | transLab _ _ _ ih ih' => exact CEqLabD16.trans ih ih'
  | eqSubLab _ _ hM ih => exact CEqLabD16.sub ih hM.sound.1
  | eqNarrowLab _ _ hL ih => exact CEqLabD16.narrow ih hL.sound.1
  | eqFrameLab _ _ F ih => exact CEqLabD16.frame hW1 ih F
  | effLab _ _ hL hM ih =>
    exact CEqLabD16.sub (CEqLabD16.narrow ih fun γ e => (LTyRD16.at_eq_of_set_eq hL γ e).subset)
      fun γ e => (LTyRD16.at_eq_of_set_eq hM γ e).superset
  | eqMeet _ _ _ ih ih' => exact CEqLabD16.meet ih ih'
  | eqExLab _ _ ih => exact CEqLabD16.exLab ih
  | congFst _ _ ih => exact CEqLabD16.fst ih
  | congSnd _ _ ih => exact CEqLabD16.snd ih
  | congPair _ _ _ ih ih' => exact CEqLabD16.pair ih ih'
  | congLam _ φ _ ih => exact CEqLabD16.lam φ ih
  | congFix _ _ _ ih ih' => exact CEqLabD16.fix ih ih'
  | congSletLab _ _ _ ih ih' => exact CEqLabD16.slet ih ih'
  | congApp _ _ v ih => exact CEqRegD16.app ih v
  | congLet _ _ ih => exact CEqRegD16.let_ ih
  | congLetpair _ _ ih => exact CEqRegD16.letpair ih
  | congOp _ v e _ ih => exact CEqRegD16.op hE hW1 hI hL _ (hSg _) v e ih
  | congOpFresh _ v e hf _ ih => exact CEqRegD16.opFresh hE hW1 hI hL _ (hfr _ hf) v e ih
  | congCase _ _ _ ih ih' => exact CEqRegD16.case ih ih'
  | congSletReg _ _ _ ih ih' => exact CEqRegD16.slet ih ih'
  | andBeta1 _ _ _ ih _ => exact CEqLabD16.of_eq hE hW1 ih.1 fun γ => CTmD16.den_fst_pair _ _ γ
  | andBeta2 _ _ _ ih _ => exact CEqLabD16.of_eq hE hW1 ih.1 fun γ => CTmD16.den_snd_pair _ _ γ
  | andEta _ _ _ ih _ => exact CEqLabD16.of_eq hE hW1 ih.1 fun γ => CTmD16.den_pair_eta _ γ
  | topEta _ _ _ ih _ => exact CEqLabD16.of_eq hE hW1 ih.1 fun γ => CTmD16.den_top_eta _ .top γ
  | arrEta _ _ _ ih _ => exact CEqLabD16.of_eq hE hW1 ih.1 fun γ => CTmD16.den_lam_eta _ γ
  | stoupBetaLab _ _ _ ih _ => exact CEqLabD16.of_eq hE hW1 ih.1 fun γ => CTmD16.den_slet_beta _ _ γ
  | @arrBeta _ _ _ _ _ _ _ _ _ r v _ _ ih _ =>
    exact CEqRegD16.of_eq hE hW1 ih.1 fun γ _ => CTmD16.den_app_lam r v γ
  | @letBeta _ _ _ _ _ _ _ _ _ r v _ _ ih _ =>
    exact CEqRegD16.of_eq hE hW1 ih.1 fun γ _ => CTmD16.den_let_beta r v γ
  | @prodBeta _ _ _ _ _ _ _ _ _ _ r v w _ _ ih _ =>
    exact CEqRegD16.of_eq hE hW1 ih.1 fun γ _ => CTmD16.den_pair_beta r v w γ
  | @prodEta _ _ _ _ _ _ _ _ _ _ r v _ _ ih _ =>
    exact CEqRegD16.of_eq hE hW1 ih.1 fun γ _ => CTmD16.den_letpair_eta r v γ
  | @sumBetaL _ _ _ _ _ _ _ _ _ _ v r₁ r₂ _ _ ih _ =>
    exact CEqRegD16.of_eq hE hW1 ih.1 fun γ _ => CTmD16.den_case_inl v r₁ r₂ γ
  | @sumBetaR _ _ _ _ _ _ _ _ _ _ v r₁ r₂ _ _ ih _ =>
    exact CEqRegD16.of_eq hE hW1 ih.1 fun γ _ => CTmD16.den_case_inr v r₁ r₂ γ
  | @sumEta _ _ _ _ _ _ _ _ _ _ v r _ _ ih _ =>
    exact CEqRegD16.of_eq hE hW1 ih.1 fun γ _ => CTmD16.den_case_eta v r γ
  | @stoupBetaReg _ _ _ _ _ _ _ _ _ t r _ _ ih _ =>
    exact CEqRegD16.of_eq hE hW1 ih.1 fun γ _ => CTmD16.den_slet_beta t r γ
  | @zeroEta _ _ _ _ _ _ _ _ r r' u _ _ ih _ =>
    exact CEqRegD16.of_eq hE hW1 ih.1 fun γ _ => CTmD16.den_zero_eta u r r' γ
  | rewrite _ r hvw _ _ ih _ =>
    exact CEqRegD16.of_eq hE hW1 ih.1 fun γ hne => CTmD16.den_rewrite r (hvw γ hne)
  | fixBeta _ _ _ ih _ => exact CEqLabD16.of_eq hE hW1 ih.1 fun γ => CTmD16.den_fix_beta _ _ γ
  | fixNat _ _ _ ih _ => exact CEqLabD16.of_eq hE hW1 ih.1 fun γ => CTmD16.den_fix_nat _ _ _ γ
  | fixDiag _ _ _ ih _ => exact CEqLabD16.of_eq hE hW1 ih.1 fun γ => CTmD16.den_fix_diag _ _ γ
  | fixUnique _ ρ hρ hwf _ _ _ ihs iht ih =>
    exact CEqLabD16.fixUnique hE hW1 ρ hρ hwf ihs.1 iht.1 ih
  | fixUnif hc hp _ _ _ _ _ ihs iht iht' ihh ih =>
    exact CEqLabD16.fixUnif hE hW1 (hU _ hc) hp ihs.1 iht.1 iht'.1 ihh.1 ih
  | fixUnifN hc hp hk _ _ _ _ _ ihs iht iht' ihh ih =>
    exact CEqLabD16.fixUnifN hE hW1 (hUN _ hc) hp hk ihs.1 iht.1 iht'.1 ihh.1 ih
  | det hc _ hnb _ hdet hnb' _ ih ih' ihe =>
    exact hDet _ hc ih.1 ih.2 (𝓔.has_fx.2 hnb) ih'.1 ih'.2 (𝓔.has_fx.2 hdet) (𝓔.has_fx.2 hnb')
      ihe
  | congObserve _ e hfun _ ih => exact CEqRegD16.observe hE hW1 e hfun ih
  | ghostAssnObserve _ r hPP' _ ih =>
    obtain rfl := AssnD16.ext hPP'
    exact CEqRegD16.refl hE hW1 ih.1
  | congFork _ hΦ hent hP _ _ ih ih' =>
    exact CEqRegD16.fork hE hW1 hP (ih.conseq (hΦ.and_ceil_entails hent)) ih'
  | congJoin _ _ ih => exact CEqRegD16.join hE hW1 ih
  | congDetach _ he _ ih => exact CEqRegD16.detach hE hW1 he ih
  | congNewlock _ hR _ ih => exact CEqRegD16.newlock hE hW1 hR ih
  | congAcquire _ _ ih => exact CEqRegD16.acquire hE hW1 ih
  | congRelease _ _ ih => exact CEqRegD16.release hE hW1 ih
  | congDestroy _ _ ih => exact CEqRegD16.destroy hE hW1 ih
  | law hc hl _ _ _ ihT ih ih' =>
    exact hLaw _ hc (hl.mono fun j hj => (ihT j hj).proof_valid) ih.1 ih'.1

section Corollaries

variable {Es : EffSemD16 I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGensD16 Es Sg 𝓔)

include hE hI hW1 hL hSg hG

theorem CDerOnD16.proof_valid {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab)
    {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) : j.Valid Es :=
  (CDerOnD16.proof_sound (fun _ => EqSemD16.ofSafe T hE hW1) hE hI hW1 hL hSg hG
    (fun b _ => EqSemD16.ofSafe_sat hE hW1 Es b) (fun h => (h.elim hR hR').elim)
    (fun _ _ => EqSemD16.ofSafe_detSound hE hW1 Es) (fun _ _ => EqSemD16.ofSafe_unif hE hW1)
    (fun _ _ => EqSemD16.Unif.unifN (EqSemD16.ofSafe_unif hE hW1)) h).proof_valid

theorem CDerOnD16.proof_valid_of (E₀ : EqSemD16 T) {R : Bool → CRuleD16 → Prop}
    (hLaw : R false .law → E₀.Sat Es 𝓔 Ax false)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → E₀.KeepsEff Es)
    (hDet : R false .det → E₀.DetSound Es) (hU : R false .fixUnif → E₀.Unif)
    (hUN : R false .fixUnifN → E₀.UnifN) {j : CJudgD16 T 𝓔}
    (h : CDerOnD16 Sg 𝓔 Ax R j) : j.Valid Es :=
  (CDerOnD16.proof_sound (E₀.pick (EqSemD16.ofSafe T hE hW1)) hE hI hW1 hL hSg hG
    (fun b hc => by
      cases b with
      | false => exact hLaw hc
      | true => exact EqSemD16.ofSafe_sat hE hW1 Es true) hK
    (fun b hc => by
      cases b with
      | false => exact hDet hc
      | true => exact EqSemD16.ofSafe_detSound hE hW1 Es)
    (fun b hc => by
      cases b with
      | false => exact hU hc
      | true => exact EqSemD16.ofSafe_unif hE hW1)
    (fun b hc => by
      cases b with
      | false => exact hUN hc
      | true => exact EqSemD16.Unif.unifN (EqSemD16.ofSafe_unif hE hW1)) h).proof_valid

theorem CDerD16.proof_sound (E : Bool → EqSemD16 T) (hLaw : ∀ b, (E b).Sat Es 𝓔 Ax b)
    (hK : (E false).KeepsEff Es) (hDet : ∀ b, (E b).DetSound Es) (hU : ∀ b, (E b).Unif)
    {j : CJudgD16 T 𝓔} (h : CDerD16 Sg 𝓔 Ax j) : j.Sem E Es :=
  CDerOnD16.proof_sound E hE hI hW1 hL hSg hG (fun b _ => hLaw b) (fun _ => hK) (fun b _ => hDet b)
    (fun b _ => hU b) (fun b _ => EqSemD16.Unif.unifN (hU b)) h.toOn

theorem CDerD16.proof_sound_inner (E₀ : EqSemD16 T) (hLaw : E₀.Sat Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    (hDet : E₀.DetSound Es) (hU : E₀.Unif) {j : CJudgD16 T 𝓔} (h : CDerD16 Sg 𝓔 Ax j) :
    j.Sem (E₀.pick (EqSemD16.ofSafe T hE hW1)) Es :=
  CDerD16.proof_sound hE hI hW1 hL hSg hG (E₀.pick (EqSemD16.ofSafe T hE hW1))
    (fun b => by
      cases b with
      | false => exact hLaw
      | true => exact EqSemD16.ofSafe_sat hE hW1 Es true) hK
    (fun b => by
      cases b with
      | false => exact hDet
      | true => exact EqSemD16.ofSafe_detSound hE hW1 Es)
    (fun b => by
      cases b with
      | false => exact hU
      | true => exact EqSemD16.ofSafe_unif hE hW1) h

end Corollaries

end Ref

end SSA
