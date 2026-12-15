module

public import Silmaril.SSA.Krishnaswami.Conc.Sound.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Sound.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T}

theorem CJudg.Sem.proof_valid {E : Bool → EqSem T} {Es : EffSem I} {j : CJudg T 𝓔} (h : j.Sem E Es) :
    j.Valid Es := by
  cases j with
  | reg => exact h
  | lab => exact h
  | eqReg b L r r' P => exact ⟨⟨CEqReg.left (E := E b) h, CEqReg.right (E := E b) h⟩, trivial⟩
  | eqLab b L t t' M => exact ⟨⟨CEqLab.left (E := E b) h, CEqLab.right (E := E b) h⟩, trivial⟩

variable {Sg : Specs I} {Ax : CAx T}

theorem CDerOn.proof_sound (E : Bool → EqSem T) {Es : EffSem I} {R : CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    (hLaw : R .law → ∀ b, (E b).Sat Es 𝓔 Ax b)
    (hK : R .eqEffectReg ∨ R .eqEffectLab → (E false).KeepsEff Es) {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) : j.Sem E Es := by
  -- the effect of a generator `g` before a continuation
  have gen : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg}
      {P : CAssn T Γ} {φ : Fx} (g ε : 𝓔.E Γ), (∀ π, 𝓔.pred π g → φ.has π) →
      CEffReg Es L r P (φ.both (𝓔.fx ε)) → CEffReg Es L r P (𝓔.fx (𝓔.seq g ε)) :=
    fun g ε hg h => h.subEff (𝓔.fx_gen g ε hg fun _ hπ => 𝓔.has_fx.2 hπ)
  -- the specification of a fresh action
  have hfr : ∀ f, Sg.fresh f → (Sg.sp f).Valid True := fun f hf a b h hh g w hj => by
    obtain ⟨O, h1, h2, h3⟩ := hSg f a b h hh g w hj
    refine ⟨O, h1, h2, fun o ho => ?_⟩
    obtain ⟨B, x, h', w', e1, e2, e3, e4, e5, e6⟩ := h3 o ho
    exact ⟨B, x, h', w', e1, e2, e3, e4, e5, fun _ => e6 hf⟩
  induction h with
  | stoup _ μ =>
    refine ⟨?_, CEffLab.stoup _⟩
    cases μ with
    | part => exact CValidLab.stoup _
    | tot => exact CValidLabT.stoup _
  | fst _ μ _ ih =>
    refine ⟨?_, CEffLab.fst ih.2⟩
    cases μ with
    | part => exact CValidLab.fst ih.1
    | tot => exact CValidLabT.fst ih.1
  | snd _ μ _ ih =>
    refine ⟨?_, CEffLab.snd ih.2⟩
    cases μ with
    | part => exact CValidLab.snd ih.1
    | tot => exact CValidLabT.snd ih.1
  | pair _ μ _ _ ih ih' =>
    refine ⟨?_, CEffLab.pair ih.2 ih'.2⟩
    cases μ with
    | part => exact CValidLab.pair ih.1 ih'.1
    | tot => exact CValidLabT.pair ih.1 ih'.1
  | top _ μ =>
    refine ⟨?_, CEffLab.top⟩
    cases μ with
    | part => exact CValidLab.top
    | tot => exact CValidLabT.top
  | lam _ μ _ ih =>
    refine ⟨?_, CEffLab.lam ih.2⟩
    cases μ with
    | part => exact CValidLab.lam _ ih.1
    | tot => exact CValidLabT.lam _ ih.1
  | fix _ _ _ ih ih' => exact ⟨CValidLab.fix hE hW1 ih.1 ih'.1, CEffLab.fix hW1 ih.2 ih'.2⟩
  | sletLab _ μ _ _ ih ih' =>
    refine ⟨?_, CEffLab.slet hW1 ih.2 ih'.2⟩
    cases μ with
    | part => exact CValidLab.slet hE hW1 ih.1 ih'.1
    | tot => exact CValidLabT.slet hE hW1 ih.1 ih'.1
  | subLab _ μ _ hM ih =>
    refine ⟨?_, CEffLab.sub ih.2 hM.sound.1 hM.sound.2⟩
    cases μ with
    | part => exact CValidLab.sub ih.1 hM.sound.1
    | tot => exact CValidLabT.sub ih.1 hM.sound.1
  | narrowLab _ μ _ hL' ih =>
    refine ⟨?_, CEffLab.narrow ih.2 hL'.sound.1 hL'.sound.2⟩
    cases μ with
    | part => exact CValidLab.narrow ih.1 hL'.sound.1
    | tot => exact CValidLabT.narrow ih.1 hL'.sound.1
  | meet _ μ _ _ ih ih' =>
    refine ⟨?_, CEffLab.meet ih.2 ih'.2⟩
    cases μ with
    | part => exact CValidLab.meet ih.1 ih'.1
    | tot => exact CValidLabT.meet ih.1 ih'.1
  | frameLab _ μ _ F ih =>
    refine ⟨?_, CEffLab.frame hW1 hL ih.2 F⟩
    cases μ with
    | part => exact CValidLab.frame hW1 ih.1 F
    | tot => exact CValidLabT.frame hW1 ih.1 F
  | exLab _ μ _ ih =>
    refine ⟨?_, CEffLab.ex hE hW1 ih.2⟩
    cases μ with
    | part => exact CValidLab.ex hE hW1 ih.1
    | tot => exact CValidLabT.ex hE hW1 ih.1
  | app _ μ _ v hφ ih =>
    refine ⟨?_, (CEffReg.app ih.2 v).subEff hφ⟩
    cases μ with
    | part => exact CValidReg.app ih.1 v
    | tot => exact CValidRegT.app ih.1 v
  | let_ _ μ _ ih =>
    refine ⟨?_, CEffReg.let_ (ih.2.subEff (𝓔.fx_wk _))⟩
    cases μ with
    | part => exact CValidReg.let_ ih.1
    | tot => exact CValidRegT.let_ ih.1
  | letpair _ μ _ ih =>
    refine ⟨?_, CEffReg.letpair (ih.2.subEff ((𝓔.fx_wk _).trans (𝓔.fx_wk _)))⟩
    cases μ with
    | part => exact CValidReg.letpair ih.1
    | tot => exact CValidRegT.letpair ih.1
  | case _ μ _ _ ih ih' =>
    refine ⟨?_, (CEffReg.case
      (ih.2.subEff ((𝓔.fx_wk _).trans (Fx.both_le_left _ _)))
      (ih'.2.subEff ((𝓔.fx_wk _).trans (Fx.both_le_right _ _)))).subEff (𝓔.fx_join _ _)⟩
    cases μ with
    | part => exact CValidReg.case ih.1 ih'.1
    | tot => exact CValidRegT.case ih.1 ih'.1
  | abort _ μ v =>
    refine ⟨?_, CEffReg.abort v⟩
    cases μ with
    | part => exact CValidReg.abort v
    | tot => exact CValidRegT.abort v
  | sletReg _ μ _ _ ih ih' =>
    refine ⟨?_, CEffReg.slet hW1 ih.2 ih'.2⟩
    cases μ with
    | part => exact CValidReg.slet hE hW1 ih.1 ih'.1
    | tot => exact CValidRegT.slet hE hW1 ih.1 ih'.1
  | conseq _ μ _ hP ih =>
    refine ⟨?_, ih.2.conseq hP⟩
    cases μ with
    | part => exact CValidReg.conseq ih.1 hP
    | tot => exact CValidRegT.conseq ih.1 hP
  | narrowReg _ μ _ hL' ih =>
    refine ⟨?_, ih.2.narrow hL'.sound.1 hL'.sound.2⟩
    cases μ with
    | part => exact CValidReg.narrow ih.1 hL'.sound.1
    | tot => exact CValidRegT.narrow ih.1 hL'.sound.1
  | or _ μ _ _ ih ih' =>
    refine ⟨?_, ih.2.or ih'.2⟩
    cases μ with
    | part => exact CValidReg.or ih.1 ih'.1
    | tot => exact CValidRegT.or ih.1 ih'.1
  | bot _ μ =>
    refine ⟨?_, CEffReg.bot⟩
    cases μ with
    | part => exact CValidReg.bot
    | tot => exact CValidRegT.bot
  | frameReg _ μ _ F ih =>
    refine ⟨?_, ih.2.frame hW1 hL F⟩
    cases μ with
    | part => exact CValidReg.frame hW1 ih.1 F
    | tot => exact CValidRegT.frame hW1 ih.1 F
  | exReg _ μ _ ih =>
    refine ⟨?_, CEffReg.ex hE hW1 (ih.2.subEff (𝓔.fx_wk _))⟩
    cases μ with
    | part => exact CValidReg.ex hE hW1 ih.1
    | tot => exact CValidRegT.ex hE hW1 ih.1
  | op _ μ v e _ ih =>
    refine ⟨?_, (CEffReg.op hW1 hL hI _ (hSg _) v e (g := 𝓔.fx (𝓔.act _ v))
      (fun π hπ γ h hh D hD hhD => hG.act _ v π (𝓔.has_fx.1 hπ) _ _ h hh D
        (supports_mono hD (supports_act v γ)) hhD)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
    cases μ with
    | part => exact CValidReg.op hE hW1 hI hL _ (hSg _) v e ih.1
    | tot => exact CValidRegT.op hE hW1 hI hL _ (hSg _) v e ih.1
  | opFresh _ μ v e hf _ ih =>
    refine ⟨?_, (CEffReg.opFresh hW1 hL hI _ (hfr _ hf) v e (g := 𝓔.fx (𝓔.act _ v))
      (fun π hπ γ h hh D hD hhD => hG.act _ v π (𝓔.has_fx.1 hπ) _ _ h hh D
        (supports_mono hD (supports_act v γ)) hhD)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
    cases μ with
    | part => exact CValidReg.opFresh hE hW1 hI hL _ (hfr _ hf) v e ih.1
    | tot => exact CValidRegT.opFresh hE hW1 hI hL _ (hfr _ hf) v e ih.1
  | inhale _ _ ih =>
    exact ⟨CValidReg.inhale hE hW1 ih.1,
      gen _ _ (fun π hπ => (𝓔.not_inhale π hπ).elim) CEffReg.none⟩
  | exhale _ μ e hd _ ih =>
    refine ⟨?_, (CEffReg.exhale hW1 hL e hd (g := 𝓔.fx 𝓔.exhale)
      (fun π hπ γ h hh D hD hhD => hG.exhale π (𝓔.has_fx.1 hπ) _ (hd γ) _ h hh D
        (supports_mono hD (supports_exhale _ γ)) hhD)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
    cases μ with
    | part => exact CValidReg.exhale hE hW1 e hd ih.1
    | tot => exact CValidRegT.exhale hE hW1 e hd ih.1
  | observe _ μ e hf _ ih =>
    refine ⟨?_, (CEffReg.observe hW1 hL e hf (g := 𝓔.fx 𝓔.observe)
      (fun π hπ γ h hh D hD hhD => hG.observe π (𝓔.has_fx.1 hπ) _ (hf γ) _ h hh D
        (supports_mono hD (supports_observe _ γ)) hhD)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
    cases μ with
    | part => exact CValidReg.observe hE hW1 e hf ih.1
    | tot => exact CValidRegT.observe hE hW1 e hf ih.1
  | new _ μ _ ih =>
    refine ⟨?_, (CEffReg.new hW1 hL (g := 𝓔.fx 𝓔.new)
      (fun π hπ D => hG.new π (𝓔.has_fx.1 hπ) D)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
    cases μ with
    | part => exact CValidReg.new hE hW1 ih.1
    | tot => exact CValidRegT.new hE hW1 ih.1
  | fork _ hP _ _ ih ih' =>
    exact ⟨CValidReg.fork hW1 hP ih.1 ih'.1,
      (CEffReg.fork hW1 hP ih.2 (ih'.2.subEff (𝓔.fx_wk _))).subEff
        (𝓔.fx_gen _ _ (𝓔.pred_fork) fun π hπ =>
          Fx.has_both.2 ⟨𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).1, 𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).2⟩)⟩
  | join _ _ ih =>
    exact ⟨CValidReg.join hW1 ih.1, gen _ _ (fun π hπ => (𝓔.not_joinT π _ hπ).elim) CEffReg.none⟩
  | detach _ μ he _ ih =>
    refine ⟨?_, gen _ _ (fun π => 𝓔.pred_detach π _) (CEffReg.detach hW1 he ih.2)⟩
    cases μ with
    | part => exact CValidReg.detach hW1 he ih.1
    | tot => exact CValidRegT.detach hW1 he ih.1
  | newlock _ μ hR hH _ ih =>
    refine ⟨?_, gen _ _ 𝓔.pred_newlock (CEffReg.newlock hW1 hR (ih.2.subEff (𝓔.fx_wk _)))⟩
    cases μ with
    | part => exact CValidReg.newlock hW1 hR ih.1
    | tot => exact CValidRegT.newlock hW1 hR (hH rfl) ih.1
  | acquire _ μ hb _ ih =>
    refine ⟨?_, gen _ _ (fun π hπ => (𝓔.not_acquire π _ hπ).elim) CEffReg.none⟩
    cases μ with
    | part => exact CValidReg.acquire hW1 ih.1
    | tot => exact CValidRegT.acquire hW1 (hb rfl) ih.1
  | acquire1 _ μ hb _ ih =>
    refine ⟨?_, gen _ _ (fun π hπ => (𝓔.not_acquire1 π _ hπ).elim) CEffReg.none⟩
    cases μ with
    | part => exact CValidReg.acquire hW1 ih.1
    | tot => exact CValidRegT.acquire hW1 (hb rfl) ih.1
  | release _ μ hH _ ih =>
    refine ⟨?_, gen _ _ (fun π => 𝓔.pred_release π _) (CEffReg.release hW1 ih.2)⟩
    cases μ with
    | part => exact CValidReg.release hW1 ih.1
    | tot => exact CValidRegT.release hW1 (hH rfl) ih.1
  | destroy _ μ _ ih =>
    refine ⟨?_, gen _ _ (fun π => 𝓔.pred_destroy π _) (CEffReg.destroy hW1 ih.2)⟩
    cases μ with
    | part => exact CValidReg.destroy hW1 ih.1
    | tot => exact CValidRegT.destroy hW1 ih.1
  | subEffectReg _ μ _ hle ih =>
    refine ⟨?_, ih.2.subEff (𝓔.fx_le hle)⟩
    cases μ with
    | part => exact ih.1
    | tot => exact ih.1
  | thenReg _ μ _ δ ih =>
    refine ⟨?_, (ih.2.then_ (𝓔.fx δ)).subEff (𝓔.fx_seq _ _)⟩
    cases μ with
    | part => exact CValidReg.then_ ih.1 _
    | tot => exact CValidRegT.then_ ih.1 _
  | thenLab _ μ _ δ ih =>
    refine ⟨?_, ih.2.then_ (𝓔.fx δ)⟩
    cases μ with
    | part => exact CValidLab.then_ ih.1 (𝓔.fx δ)
    | tot => exact CValidLabT.then_ ih.1 (𝓔.fx δ)
  | roInv _ μ _ hro F' F δ ih =>
    refine ⟨?_, (ih.2.roInv hW1 hL hro (𝓔.fx δ)).subEff (𝓔.fx_seq _ _)⟩
    cases μ with
    | part => exact CValidReg.roInv hW1 ih.1 ih.2 hro (𝓔.fx δ)
    | tot => exact CValidRegT.roInv hW1 ih.1 ih.2 hro (𝓔.fx δ)
  | fixTotal _ ρ hρ hwf _ _ ih ih' =>
    exact ⟨CValidLabT.fix hE hW1 ρ hρ hwf ih.1 ih'.1, CEffLab.fixTotal hE hW1 ρ hρ ih.2 ih'.2⟩
  | forgetLab _ _ ih => exact ⟨CValidLabT.forget ih.1, ih.2⟩
  | forgetReg _ _ ih => exact ⟨CValidRegT.forget ih.1, ih.2⟩
  | inhaleTotal _ hav _ ih =>
    exact ⟨CValidRegT.inhale hE hW1 hW2 hav ih.1,
      gen _ _ (fun π hπ => (𝓔.not_inhale π hπ).elim) CEffReg.none⟩
  | forkTotal _ hP hH _ _ ih ih' =>
    exact ⟨CValidRegT.fork hW1 hP hH ih.1 ih'.1,
      (CEffReg.forkObs hW1 hP ih.2 (ih'.2.subEff (𝓔.fx_wk _))).subEff
        (𝓔.fx_gen _ _ (𝓔.pred_fork) fun π hπ =>
          Fx.has_both.2 ⟨𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).1, 𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).2⟩)⟩
  | joinTotal _ hb _ ih =>
    exact ⟨CValidRegT.join hW1 hb ih.1,
      gen _ _ (fun π hπ => (𝓔.not_joinT π _ hπ).elim) CEffReg.none⟩
  | eqEffectReg hc μ _ _ _ ih ihe ih' =>
    refine ⟨?_, CEffReg.of_eq hW1 (hK (.inl hc)) ihe ih'.2⟩
    cases μ with
    | part => exact ih.1
    | tot => exact ih.1
  | eqEffectLab hc μ _ hM _ _ ih ihe ih' =>
    refine ⟨?_, CEffLab.of_eq hW1 (hK (.inr hc)) ihe ih'.2⟩
    cases μ with
    | part => exact CValidLab.sub ih.1 fun γ e => (LTyR.at_eq_of_set_eq hM γ e).superset
    | tot => exact CValidLabT.sub ih.1 fun γ e => (LTyR.at_eq_of_set_eq hM γ e).superset
  | reflReg _ _ ih => exact CEqReg.refl hE hW1 ih.1
  | symmReg _ _ ih => exact CEqReg.symm ih
  | transReg _ _ _ ih ih' => exact CEqReg.trans ih ih'
  | eqConseq _ _ hP ih => exact CEqReg.conseq ih hP
  | eqNarrowReg _ _ hL ih => exact CEqReg.narrow ih hL.sound.1
  | eqOr _ _ _ ih ih' => exact CEqReg.or ih ih'
  | eqEx _ _ ih => exact CEqReg.ex ih
  | eqBot _ => exact CEqReg.bot
  | eqFrameReg _ _ F ih => exact CEqReg.frame hW1 ih F
  | effReg _ _ hL ih =>
    exact CEqReg.narrow ih fun γ e => (LTyR.at_eq_of_set_eq hL γ e).subset
  | reflLab _ _ ih => exact CEqLab.refl hE hW1 ih.1
  | symmLab _ _ ih => exact CEqLab.symm ih
  | transLab _ _ _ ih ih' => exact CEqLab.trans ih ih'
  | eqSubLab _ _ hM ih => exact CEqLab.sub ih hM.sound.1
  | eqNarrowLab _ _ hL ih => exact CEqLab.narrow ih hL.sound.1
  | eqFrameLab _ _ F ih => exact CEqLab.frame hW1 ih F
  | effLab _ _ hL hM ih =>
    exact CEqLab.sub (CEqLab.narrow ih fun γ e => (LTyR.at_eq_of_set_eq hL γ e).subset)
      fun γ e => (LTyR.at_eq_of_set_eq hM γ e).superset
  | congFst _ _ ih => exact CEqLab.fst ih
  | congSnd _ _ ih => exact CEqLab.snd ih
  | congPair _ _ _ ih ih' => exact CEqLab.pair ih ih'
  | congLam _ φ _ ih => exact CEqLab.lam φ ih
  | congFix _ _ _ ih ih' => exact CEqLab.fix ih ih'
  | congSletLab _ _ _ ih ih' => exact CEqLab.slet ih ih'
  | congApp _ _ v ih => exact CEqReg.app ih v
  | congLet _ _ ih => exact CEqReg.let_ ih
  | congLetpair _ _ ih => exact CEqReg.letpair ih
  | congOp _ v e _ ih => exact CEqReg.op hE hW1 hI hL _ (hSg _) v e ih
  | congOpFresh _ v e hf _ ih => exact CEqReg.opFresh hE hW1 hI hL _ (hfr _ hf) v e ih
  | congCase _ _ _ ih ih' => exact CEqReg.case ih ih'
  | congSletReg _ _ _ ih ih' => exact CEqReg.slet ih ih'
  | andBeta1 _ _ _ ih _ => exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_fst_pair _ _ γ
  | andBeta2 _ _ _ ih _ => exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_snd_pair _ _ γ
  | andEta _ _ _ ih _ => exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_pair_eta _ γ
  | topEta _ _ _ ih _ => exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_top_eta _ .top γ
  | arrEta _ _ _ ih _ => exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_lam_eta _ γ
  | stoupBetaLab _ _ _ ih _ => exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_slet_beta _ _ γ
  | @arrBeta _ _ _ _ _ _ _ _ _ r v _ _ ih _ =>
    exact CEqReg.of_eq hE hW1 ih.1 fun γ _ => CTm.den_app_lam r v γ
  | @letBeta _ _ _ _ _ _ _ _ _ r v _ _ ih _ =>
    exact CEqReg.of_eq hE hW1 ih.1 fun γ _ => CTm.den_let_beta r v γ
  | @prodBeta _ _ _ _ _ _ _ _ _ _ r v w _ _ ih _ =>
    exact CEqReg.of_eq hE hW1 ih.1 fun γ _ => CTm.den_pair_beta r v w γ
  | @prodEta _ _ _ _ _ _ _ _ _ _ r v _ _ ih _ =>
    exact CEqReg.of_eq hE hW1 ih.1 fun γ _ => CTm.den_letpair_eta r v γ
  | @sumBetaL _ _ _ _ _ _ _ _ _ _ v r₁ r₂ _ _ ih _ =>
    exact CEqReg.of_eq hE hW1 ih.1 fun γ _ => CTm.den_case_inl v r₁ r₂ γ
  | @sumBetaR _ _ _ _ _ _ _ _ _ _ v r₁ r₂ _ _ ih _ =>
    exact CEqReg.of_eq hE hW1 ih.1 fun γ _ => CTm.den_case_inr v r₁ r₂ γ
  | @sumEta _ _ _ _ _ _ _ _ _ _ v r _ _ ih _ =>
    exact CEqReg.of_eq hE hW1 ih.1 fun γ _ => CTm.den_case_eta v r γ
  | @stoupBetaReg _ _ _ _ _ _ _ _ _ t r _ _ ih _ =>
    exact CEqReg.of_eq hE hW1 ih.1 fun γ _ => CTm.den_slet_beta t r γ
  | @zeroEta _ _ _ _ _ _ _ _ r r' u _ _ ih _ =>
    exact CEqReg.of_eq hE hW1 ih.1 fun γ _ => CTm.den_zero_eta u r r' γ
  | rewrite _ r hvw _ _ ih _ =>
    exact CEqReg.of_eq hE hW1 ih.1 fun γ hne => CTm.den_rewrite r (hvw γ hne)
  | fixBeta _ _ _ ih _ => exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_fix_beta _ _ γ
  | fixNat _ _ _ ih _ => exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_fix_nat _ _ _ γ
  | fixDiag _ _ _ ih _ => exact CEqLab.of_eq hE hW1 ih.1 fun γ => CTm.den_fix_diag _ _ γ
  | fixUnique _ ρ hρ hwf _ _ _ ihs iht ih =>
    exact CEqLab.fixUnique hE hW1 ρ hρ hwf ihs.1 iht.1 ih
  | congInhale _ _ ih => exact CEqReg.inhale hE hW1 ih
  | congExhale _ e hdet _ ih => exact CEqReg.exhale hE hW1 e hdet ih
  | congObserve _ e hfun _ ih => exact CEqReg.observe hE hW1 e hfun ih
  | congNew _ _ ih => exact CEqReg.new hE hW1 ih
  | ghostAssnInhale _ r hPP' _ ih =>
    obtain rfl := Assn.ext hPP'
    exact CEqReg.refl hE hW1 ih.1
  | ghostAssnExhale _ r hPP' _ ih =>
    obtain rfl := Assn.ext hPP'
    exact CEqReg.refl hE hW1 ih.1
  | ghostAssnObserve _ r hPP' _ ih =>
    obtain rfl := Assn.ext hPP'
    exact CEqReg.refl hE hW1 ih.1
  | congFork _ hP _ _ ih ih' => exact CEqReg.fork hE hW1 hP ih ih'
  | congJoin _ _ ih => exact CEqReg.join hE hW1 ih
  | congDetach _ he _ ih => exact CEqReg.detach hE hW1 he ih
  | congNewlock _ hR _ ih => exact CEqReg.newlock hE hW1 hR ih
  | congAcquire _ _ ih => exact CEqReg.acquire hE hW1 ih
  | congRelease _ _ ih => exact CEqReg.release hE hW1 ih
  | congDestroy _ _ ih => exact CEqReg.destroy hE hW1 ih
  | law hc hl _ _ _ ihT ih ih' =>
    exact hLaw hc _ (hl.mono fun j hj => (ihT j hj).proof_valid) ih.1 ih'.1

section Corollaries

variable {Es : EffSem I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)

include hE hI hW1 hW2 hL hSg hG

theorem CDer.proof_sound (E : Bool → EqSem T) (hLaw : ∀ b, (E b).Sat Es 𝓔 Ax b)
    (hK : (E false).KeepsEff Es) {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) : j.Sem E Es :=
  CDerOn.proof_sound E hE hI hW1 hW2 hL hSg hG (fun _ => hLaw) (fun _ => hK) h.toOn

theorem CDer.proof_sound_inner (E₀ : EqSem T) (hLaw : E₀.Sat Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) :
    j.Sem (E₀.pick (EqSem.ofSafe T hE hW1)) Es :=
  CDer.proof_sound hE hI hW1 hW2 hL hSg hG (E₀.pick (EqSem.ofSafe T hE hW1))
    (fun b => by
      cases b with
      | false => exact hLaw
      | true => exact EqSem.ofSafe_sat hE hW1 Es true) hK h

end Corollaries

end Ref

end SSA
