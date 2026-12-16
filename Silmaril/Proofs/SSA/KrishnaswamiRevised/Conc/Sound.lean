module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.Sound.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Sound.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T}

theorem CJudgRev.Sem.proof_valid {E : Bool → EqSemRev T} {Es : EffSem I} {j : CJudgRev T 𝓔} (h : j.Sem E Es) :
    j.Valid Es := by
  cases j with
  | reg => exact h
  | lab => exact h
  | eqReg b L r r' P => exact ⟨⟨CEqRegRev.left (E := E b) h, CEqRegRev.right (E := E b) h⟩, trivial⟩
  | eqLab b L t t' M => exact ⟨⟨CEqLabRev.left (E := E b) h, CEqLabRev.right (E := E b) h⟩, trivial⟩

theorem CEffRegRev.proof_subEffect {Es : EffSem I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ} (h : CEffRegRev Es L r P (𝓔.fx ε))
    (hle : 𝓔.le P ε ε') : CEffRegRev Es L r P (𝓔.fx ε') := by
  by_cases hP : P.Entails .bot
  · exact fun _ _ γ q hq => (hP γ hq).elim
  · exact h.subEff (𝓔.fx_le hle hP)

variable {Sg : Specs I} {Ax : CAx T}

theorem CDerOnRev.proof_sound (E : Bool → EqSemRev T) {Es : EffSem I} {R : CRuleRev → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGensRev Es Sg 𝓔)
    (hLaw : R .law → ∀ b, (E b).Sat Es 𝓔 Ax b)
    (hK : R .eqEffectReg ∨ R .eqEffectLab → (E false).KeepsEff Es)
    (hDet : R .det → ∀ b, (E b).DetSound Es) (hU : R .fixUnif → ∀ b, (E b).Unif)
    {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) : j.Sem E Es := by
  -- the effect of a generator `g` before a continuation
  have gen : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg}
      {P : CAssn T Γ} {φ : Fx} (g ε : 𝓔.E Γ), (∀ π, 𝓔.pred π g → φ.has π) →
      CEffRegRev Es L r P (φ.both (𝓔.fx ε)) → CEffRegRev Es L r P (𝓔.fx (𝓔.seq g ε)) :=
    fun g ε hg h => h.subEff (𝓔.fx_gen g ε hg fun _ hπ => 𝓔.has_fx.2 hπ)
  -- the specification of a fresh action
  have hfr : ∀ f, Sg.fresh f → (Sg.sp f).Valid True := fun f hf a b h hh g w hj => by
    obtain ⟨O, h1, h2, h3⟩ := hSg f a b h hh g w hj
    refine ⟨O, h1, h2, fun o ho => ?_⟩
    obtain ⟨B, x, h', w', e1, e2, e3, e4, e5, e6⟩ := h3 o ho
    exact ⟨B, x, h', w', e1, e2, e3, e4, e5, fun _ => e6 hf⟩
  induction h with
  | stoup _ μ =>
    refine ⟨?_, CEffLabRev.stoup _⟩
    cases μ with
    | part => exact CValidLabRev.stoup _
    | tot => exact CValidLabTRev.stoup _
  | fst _ μ _ ih =>
    refine ⟨?_, CEffLabRev.fst ih.2⟩
    cases μ with
    | part => exact CValidLabRev.fst ih.1
    | tot => exact CValidLabTRev.fst ih.1
  | snd _ μ _ ih =>
    refine ⟨?_, CEffLabRev.snd ih.2⟩
    cases μ with
    | part => exact CValidLabRev.snd ih.1
    | tot => exact CValidLabTRev.snd ih.1
  | pair _ μ _ _ ih ih' =>
    refine ⟨?_, CEffLabRev.pair ih.2 ih'.2⟩
    cases μ with
    | part => exact CValidLabRev.pair ih.1 ih'.1
    | tot => exact CValidLabTRev.pair ih.1 ih'.1
  | top _ μ =>
    refine ⟨?_, CEffLabRev.top⟩
    cases μ with
    | part => exact CValidLabRev.top
    | tot => exact CValidLabTRev.top
  | lam _ μ _ ih =>
    refine ⟨?_, CEffLabRev.lam ih.2⟩
    cases μ with
    | part => exact CValidLabRev.lam _ ih.1
    | tot => exact CValidLabTRev.lam _ ih.1
  | fix _ _ _ ih ih' => exact ⟨CValidLabRev.fix hE hW1 ih.1 ih'.1, CEffLabRev.fix hW1 ih.2 ih'.2⟩
  | sletLab _ μ _ _ ih ih' =>
    refine ⟨?_, CEffLabRev.slet hW1 ih.2 ih'.2⟩
    cases μ with
    | part => exact CValidLabRev.slet hE hW1 ih.1 ih'.1
    | tot => exact CValidLabTRev.slet hE hW1 ih.1 ih'.1
  | subLab _ μ _ hM ih =>
    refine ⟨?_, CEffLabRev.sub ih.2 hM.sound.1 hM.sound.2⟩
    cases μ with
    | part => exact CValidLabRev.sub ih.1 hM.sound.1
    | tot => exact CValidLabTRev.sub ih.1 hM.sound.1
  | narrowLab _ μ _ hL' ih =>
    refine ⟨?_, CEffLabRev.narrow ih.2 hL'.sound.1 hL'.sound.2⟩
    cases μ with
    | part => exact CValidLabRev.narrow ih.1 hL'.sound.1
    | tot => exact CValidLabTRev.narrow ih.1 hL'.sound.1
  | meet _ μ _ _ ih ih' =>
    refine ⟨?_, CEffLabRev.meet ih.2 ih'.2⟩
    cases μ with
    | part => exact CValidLabRev.meet ih.1 ih'.1
    | tot => exact CValidLabTRev.meet ih.1 ih'.1
  | frameLab _ μ _ F ih =>
    refine ⟨?_, CEffLabRev.frame hW1 hL ih.2 F⟩
    cases μ with
    | part => exact CValidLabRev.frame hW1 ih.1 F
    | tot => exact CValidLabTRev.frame hW1 ih.1 F
  | exLab _ μ _ ih =>
    refine ⟨?_, CEffLabRev.ex hE hW1 ih.2⟩
    cases μ with
    | part => exact CValidLabRev.ex hE hW1 ih.1
    | tot => exact CValidLabTRev.ex hE hW1 ih.1
  | app _ μ _ v hφ ih =>
    refine ⟨?_, (CEffRegRev.app ih.2 v).subEff hφ⟩
    cases μ with
    | part => exact CValidRegRev.app ih.1 v
    | tot => exact CValidRegTRev.app ih.1 v
  | let_ _ μ _ ih =>
    refine ⟨?_, CEffRegRev.let_ (ih.2.subEff (𝓔.fx_wk _))⟩
    cases μ with
    | part => exact CValidRegRev.let_ ih.1
    | tot => exact CValidRegTRev.let_ ih.1
  | letpair _ μ _ ih =>
    refine ⟨?_, CEffRegRev.letpair (ih.2.subEff ((𝓔.fx_wk _).trans (𝓔.fx_wk _)))⟩
    cases μ with
    | part => exact CValidRegRev.letpair ih.1
    | tot => exact CValidRegTRev.letpair ih.1
  | case _ μ _ _ ih ih' =>
    refine ⟨?_, (CEffRegRev.case
      (ih.2.subEff ((𝓔.fx_wk _).trans (Fx.both_le_left _ _)))
      (ih'.2.subEff ((𝓔.fx_wk _).trans (Fx.both_le_right _ _)))).subEff (𝓔.fx_join _ _)⟩
    cases μ with
    | part => exact CValidRegRev.case ih.1 ih'.1
    | tot => exact CValidRegTRev.case ih.1 ih'.1
  | abort _ μ v =>
    refine ⟨?_, CEffRegRev.abort v⟩
    cases μ with
    | part => exact CValidRegRev.abort v
    | tot => exact CValidRegTRev.abort v
  | sletReg _ μ _ _ ih ih' =>
    refine ⟨?_, CEffRegRev.slet hW1 ih.2 ih'.2⟩
    cases μ with
    | part => exact CValidRegRev.slet hE hW1 ih.1 ih'.1
    | tot => exact CValidRegTRev.slet hE hW1 ih.1 ih'.1
  | conseq _ μ _ hP ih =>
    refine ⟨?_, ih.2.conseq hP⟩
    cases μ with
    | part => exact CValidRegRev.conseq ih.1 hP
    | tot => exact CValidRegTRev.conseq ih.1 hP
  | narrowReg _ μ _ hL' ih =>
    refine ⟨?_, ih.2.narrow hL'.sound.1 hL'.sound.2⟩
    cases μ with
    | part => exact CValidRegRev.narrow ih.1 hL'.sound.1
    | tot => exact CValidRegTRev.narrow ih.1 hL'.sound.1
  | or _ μ _ _ ih ih' =>
    refine ⟨?_, ih.2.or ih'.2⟩
    cases μ with
    | part => exact CValidRegRev.or ih.1 ih'.1
    | tot => exact CValidRegTRev.or ih.1 ih'.1
  | bot _ μ =>
    refine ⟨?_, CEffRegRev.bot⟩
    cases μ with
    | part => exact CValidRegRev.bot
    | tot => exact CValidRegTRev.bot
  | frameReg _ μ _ F ih =>
    refine ⟨?_, ih.2.frame hW1 hL F⟩
    cases μ with
    | part => exact CValidRegRev.frame hW1 ih.1 F
    | tot => exact CValidRegTRev.frame hW1 ih.1 F
  | exReg _ μ _ ih =>
    refine ⟨?_, CEffRegRev.ex hE hW1 (ih.2.subEff (𝓔.fx_wk _))⟩
    cases μ with
    | part => exact CValidRegRev.ex hE hW1 ih.1
    | tot => exact CValidRegTRev.ex hE hW1 ih.1
  | op _ μ v e _ ih =>
    refine ⟨?_, (CEffRegRev.op hW1 hL hI _ (hSg _) v e (g := 𝓔.fx (𝓔.act _ v))
      (fun π hπ γ h hh D hD hhD => hG.act _ v π (𝓔.has_fx.1 hπ) _ _ h hh D
        (supports_mono hD (supports_act v γ)) hhD)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
    cases μ with
    | part => exact CValidRegRev.op hE hW1 hI hL _ (hSg _) v e ih.1
    | tot => exact CValidRegTRev.op hE hW1 hI hL _ (hSg _) v e ih.1
  | opFresh _ μ v e hf _ ih =>
    refine ⟨?_, (CEffRegRev.opFresh hW1 hL hI _ (hfr _ hf) v e (g := 𝓔.fx (𝓔.act _ v))
      (fun π hπ γ h hh D hD hhD => hG.act _ v π (𝓔.has_fx.1 hπ) _ _ h hh D
        (supports_mono hD (supports_act v γ)) hhD)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
    cases μ with
    | part => exact CValidRegRev.opFresh hE hW1 hI hL _ (hfr _ hf) v e ih.1
    | tot => exact CValidRegTRev.opFresh hE hW1 hI hL _ (hfr _ hf) v e ih.1
  | inhale _ _ ih =>
    exact ⟨CValidRegRev.inhale hE hW1 ih.1,
      gen _ _ (fun π hπ => (𝓔.not_inhale π hπ).elim) CEffRegRev.none⟩
  | exhale _ μ e hd _ ih =>
    refine ⟨?_, (CEffRegRev.exhale hW1 hL e hd (g := 𝓔.fx 𝓔.exhale)
      (fun π hπ γ h hh D hD hhD => hG.exhale π (𝓔.has_fx.1 hπ) _ (hd γ) _ h hh D
        (supports_mono hD (supports_exhale _ γ)) hhD)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
    cases μ with
    | part => exact CValidRegRev.exhale hE hW1 e hd ih.1
    | tot => exact CValidRegTRev.exhale hE hW1 e hd ih.1
  | observe _ μ e hf _ ih =>
    refine ⟨?_, (CEffRegRev.observe hW1 hL e hf (g := 𝓔.fx 𝓔.observe)
      (fun π hπ γ h hh D hD hhD => hG.observe π (𝓔.has_fx.1 hπ) _ (hf γ) _ h hh D
        (supports_mono hD (supports_observe _ γ)) hhD)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
    cases μ with
    | part => exact CValidRegRev.observe hE hW1 e hf ih.1
    | tot => exact CValidRegTRev.observe hE hW1 e hf ih.1
  | new _ μ _ ih =>
    refine ⟨?_, (CEffRegRev.new hW1 hL (g := 𝓔.fx 𝓔.new)
      (fun π hπ D => hG.new π (𝓔.has_fx.1 hπ) D)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
    cases μ with
    | part => exact CValidRegRev.new hE hW1 ih.1
    | tot => exact CValidRegTRev.new hE hW1 ih.1
  | fork _ hP _ _ ih ih' =>
    exact ⟨CValidRegRev.fork hW1 hP ih.1 ih'.1,
      (CEffRegRev.fork hW1 hP ih.2 (ih'.2.subEff (𝓔.fx_wk _))).subEff
        (𝓔.fx_gen _ _ (𝓔.pred_fork) fun π hπ =>
          Fx.has_both.2 ⟨𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).1, 𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).2⟩)⟩
  | join _ _ ih =>
    exact ⟨CValidRegRev.join hW1 ih.1, gen _ _ (fun π hπ => (𝓔.not_joinT π _ hπ).elim) CEffRegRev.none⟩
  | detach _ μ he _ ih =>
    refine ⟨?_, gen _ _ (fun π => 𝓔.pred_detach π _) (CEffRegRev.detach hW1 he ih.2)⟩
    cases μ with
    | part => exact CValidRegRev.detach hW1 he ih.1
    | tot => exact CValidRegTRev.detach hW1 he ih.1
  | newlock _ μ hR hH _ ih =>
    refine ⟨?_, gen _ _ 𝓔.pred_newlock (CEffRegRev.newlock hW1 hR (ih.2.subEff (𝓔.fx_wk _)))⟩
    cases μ with
    | part => exact CValidRegRev.newlock hW1 hR ih.1
    | tot => exact CValidRegTRev.newlock hW1 hR (hH rfl) ih.1
  | acquire _ μ hb _ ih =>
    refine ⟨?_, gen _ _ (fun π hπ => (𝓔.not_acquire π _ hπ).elim) CEffRegRev.none⟩
    cases μ with
    | part => exact CValidRegRev.acquire hW1 ih.1
    | tot => exact CValidRegTRev.acquire hW1 (hb rfl) ih.1
  | acquire1 _ μ hb _ ih =>
    refine ⟨?_, gen _ _ (fun π hπ => (𝓔.not_acquire1 π _ hπ).elim) CEffRegRev.none⟩
    cases μ with
    | part => exact CValidRegRev.acquire hW1 ih.1
    | tot => exact CValidRegTRev.acquire hW1 (hb rfl) ih.1
  | release _ μ hH _ ih =>
    refine ⟨?_, gen _ _ (fun π => 𝓔.pred_release π _) (CEffRegRev.release hW1 ih.2)⟩
    cases μ with
    | part => exact CValidRegRev.release hW1 ih.1
    | tot => exact CValidRegTRev.release hW1 (hH rfl) ih.1
  | destroy _ μ _ ih =>
    refine ⟨?_, gen _ _ (fun π => 𝓔.pred_destroy π _) (CEffRegRev.destroy hW1 ih.2)⟩
    cases μ with
    | part => exact CValidRegRev.destroy hW1 ih.1
    | tot => exact CValidRegTRev.destroy hW1 ih.1
  | subEffectReg _ μ _ hle ih =>
    refine ⟨?_, ih.2.proof_subEffect hle⟩
    cases μ with
    | part => exact ih.1
    | tot => exact ih.1
  | thenReg _ μ _ δ ih =>
    refine ⟨?_, (ih.2.then_ (𝓔.fx δ)).subEff (𝓔.fx_seq _ _)⟩
    cases μ with
    | part => exact CValidRegRev.then_ ih.1 _
    | tot => exact CValidRegTRev.then_ ih.1 _
  | thenLab _ μ _ δ ih =>
    refine ⟨?_, ih.2.then_ (𝓔.fx δ)⟩
    cases μ with
    | part => exact CValidLabRev.then_ ih.1 (𝓔.fx δ)
    | tot => exact CValidLabTRev.then_ ih.1 (𝓔.fx δ)
  | roInv _ μ _ hro F' F δ ih =>
    refine ⟨?_, (ih.2.roInv hW1 hL hro (𝓔.fx δ)).subEff (𝓔.fx_seq _ _)⟩
    cases μ with
    | part => exact CValidRegRev.roInv hW1 ih.1 ih.2 hro (𝓔.fx δ)
    | tot => exact CValidRegTRev.roInv hW1 ih.1 ih.2 hro (𝓔.fx δ)
  | fixTotal _ ρ hρ hwf _ _ ih ih' =>
    exact ⟨CValidLabTRev.fix hE hW1 ρ hρ hwf ih.1 ih'.1, CEffLabRev.fixTotal hE hW1 ρ hρ ih.2 ih'.2⟩
  | forgetLab _ _ ih => exact ⟨CValidLabTRev.forget ih.1, ih.2⟩
  | forgetReg _ _ ih => exact ⟨CValidRegTRev.forget ih.1, ih.2⟩
  | inhaleTotal _ hav _ ih =>
    exact ⟨CValidRegTRev.inhale hE hW1 hW2 hav ih.1,
      gen _ _ (fun π hπ => (𝓔.not_inhale π hπ).elim) CEffRegRev.none⟩
  | forkTotal _ hP hH _ _ ih ih' =>
    exact ⟨CValidRegTRev.fork hW1 hP hH ih.1 ih'.1,
      (CEffRegRev.forkObs hW1 hP ih.2 (ih'.2.subEff (𝓔.fx_wk _))).subEff
        (𝓔.fx_gen _ _ (𝓔.pred_fork) fun π hπ =>
          Fx.has_both.2 ⟨𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).1, 𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).2⟩)⟩
  | joinTotal _ hb _ ih =>
    exact ⟨CValidRegTRev.join hW1 hb ih.1,
      gen _ _ (fun π hπ => (𝓔.not_joinT π _ hπ).elim) CEffRegRev.none⟩
  | eqEffectReg hc μ _ _ _ ih ihe ih' =>
    refine ⟨?_, CEffRegRev.of_eq hW1 (hK (.inl hc)) ihe ih'.2⟩
    cases μ with
    | part => exact ih.1
    | tot => exact ih.1
  | eqEffectLab hc μ _ hM _ _ ih ihe ih' =>
    refine ⟨?_, CEffLabRev.of_eq hW1 (hK (.inr hc)) ihe ih'.2⟩
    cases μ with
    | part => exact CValidLabRev.sub ih.1 fun γ e => (LTyR.at_eq_of_set_eq hM γ e).superset
    | tot => exact CValidLabTRev.sub ih.1 fun γ e => (LTyR.at_eq_of_set_eq hM γ e).superset
  | reflReg _ _ ih => exact CEqRegRev.refl hE hW1 ih.1
  | symmReg _ _ ih => exact CEqRegRev.symm ih
  | transReg _ _ _ ih ih' => exact CEqRegRev.trans ih ih'
  | eqConseq _ _ hP ih => exact CEqRegRev.conseq ih hP
  | eqNarrowReg _ _ hL ih => exact CEqRegRev.narrow ih hL.sound.1
  | eqOr _ _ _ ih ih' => exact CEqRegRev.or ih ih'
  | eqEx _ _ ih => exact CEqRegRev.ex ih
  | eqBot _ => exact CEqRegRev.bot
  | eqFrameReg _ _ F ih => exact CEqRegRev.frame hW1 ih F
  | effReg _ _ hL ih =>
    exact CEqRegRev.narrow ih fun γ e => (LTyR.at_eq_of_set_eq hL γ e).subset
  | reflLab _ _ ih => exact CEqLabRev.refl hE hW1 ih.1
  | symmLab _ _ ih => exact CEqLabRev.symm ih
  | transLab _ _ _ ih ih' => exact CEqLabRev.trans ih ih'
  | eqSubLab _ _ hM ih => exact CEqLabRev.sub ih hM.sound.1
  | eqNarrowLab _ _ hL ih => exact CEqLabRev.narrow ih hL.sound.1
  | eqFrameLab _ _ F ih => exact CEqLabRev.frame hW1 ih F
  | effLab _ _ hL hM ih =>
    exact CEqLabRev.sub (CEqLabRev.narrow ih fun γ e => (LTyR.at_eq_of_set_eq hL γ e).subset)
      fun γ e => (LTyR.at_eq_of_set_eq hM γ e).superset
  | eqMeet _ _ _ ih ih' => exact CEqLabRev.meet ih ih'
  | eqExLab _ _ ih => exact CEqLabRev.exLab ih
  | congFst _ _ ih => exact CEqLabRev.fst ih
  | congSnd _ _ ih => exact CEqLabRev.snd ih
  | congPair _ _ _ ih ih' => exact CEqLabRev.pair ih ih'
  | congLam _ φ _ ih => exact CEqLabRev.lam φ ih
  | congFix _ _ _ ih ih' => exact CEqLabRev.fix ih ih'
  | congSletLab _ _ _ ih ih' => exact CEqLabRev.slet ih ih'
  | congApp _ _ v ih => exact CEqRegRev.app ih v
  | congLet _ _ ih => exact CEqRegRev.let_ ih
  | congLetpair _ _ ih => exact CEqRegRev.letpair ih
  | congOp _ v e _ ih => exact CEqRegRev.op hE hW1 hI hL _ (hSg _) v e ih
  | congOpFresh _ v e hf _ ih => exact CEqRegRev.opFresh hE hW1 hI hL _ (hfr _ hf) v e ih
  | congCase _ _ _ ih ih' => exact CEqRegRev.case ih ih'
  | congSletReg _ _ _ ih ih' => exact CEqRegRev.slet ih ih'
  | andBeta1 _ _ _ ih _ => exact CEqLabRev.of_eq hE hW1 ih.1 fun γ => CTm.den_fst_pair _ _ γ
  | andBeta2 _ _ _ ih _ => exact CEqLabRev.of_eq hE hW1 ih.1 fun γ => CTm.den_snd_pair _ _ γ
  | andEta _ _ _ ih _ => exact CEqLabRev.of_eq hE hW1 ih.1 fun γ => CTm.den_pair_eta _ γ
  | topEta _ _ _ ih _ => exact CEqLabRev.of_eq hE hW1 ih.1 fun γ => CTm.den_top_eta _ .top γ
  | arrEta _ _ _ ih _ => exact CEqLabRev.of_eq hE hW1 ih.1 fun γ => CTm.den_lam_eta _ γ
  | stoupBetaLab _ _ _ ih _ => exact CEqLabRev.of_eq hE hW1 ih.1 fun γ => CTm.den_slet_beta _ _ γ
  | @arrBeta _ _ _ _ _ _ _ _ _ r v _ _ ih _ =>
    exact CEqRegRev.of_eq hE hW1 ih.1 fun γ _ => CTm.den_app_lam r v γ
  | @letBeta _ _ _ _ _ _ _ _ _ r v _ _ ih _ =>
    exact CEqRegRev.of_eq hE hW1 ih.1 fun γ _ => CTm.den_let_beta r v γ
  | @prodBeta _ _ _ _ _ _ _ _ _ _ r v w _ _ ih _ =>
    exact CEqRegRev.of_eq hE hW1 ih.1 fun γ _ => CTm.den_pair_beta r v w γ
  | @prodEta _ _ _ _ _ _ _ _ _ _ r v _ _ ih _ =>
    exact CEqRegRev.of_eq hE hW1 ih.1 fun γ _ => CTm.den_letpair_eta r v γ
  | @sumBetaL _ _ _ _ _ _ _ _ _ _ v r₁ r₂ _ _ ih _ =>
    exact CEqRegRev.of_eq hE hW1 ih.1 fun γ _ => CTm.den_case_inl v r₁ r₂ γ
  | @sumBetaR _ _ _ _ _ _ _ _ _ _ v r₁ r₂ _ _ ih _ =>
    exact CEqRegRev.of_eq hE hW1 ih.1 fun γ _ => CTm.den_case_inr v r₁ r₂ γ
  | @sumEta _ _ _ _ _ _ _ _ _ _ v r _ _ ih _ =>
    exact CEqRegRev.of_eq hE hW1 ih.1 fun γ _ => CTm.den_case_eta v r γ
  | @stoupBetaReg _ _ _ _ _ _ _ _ _ t r _ _ ih _ =>
    exact CEqRegRev.of_eq hE hW1 ih.1 fun γ _ => CTm.den_slet_beta t r γ
  | @zeroEta _ _ _ _ _ _ _ _ r r' u _ _ ih _ =>
    exact CEqRegRev.of_eq hE hW1 ih.1 fun γ _ => CTm.den_zero_eta u r r' γ
  | rewrite _ r hvw _ _ ih _ =>
    exact CEqRegRev.of_eq hE hW1 ih.1 fun γ hne => CTm.den_rewrite r (hvw γ hne)
  | fixBeta _ _ _ ih _ => exact CEqLabRev.of_eq hE hW1 ih.1 fun γ => CTm.den_fix_beta _ _ γ
  | fixNat _ _ _ ih _ => exact CEqLabRev.of_eq hE hW1 ih.1 fun γ => CTm.den_fix_nat _ _ _ γ
  | fixDiag _ _ _ ih _ => exact CEqLabRev.of_eq hE hW1 ih.1 fun γ => CTm.den_fix_diag _ _ γ
  | fixUnique _ ρ hρ hwf _ _ _ ihs iht ih =>
    exact CEqLabRev.fixUnique hE hW1 ρ hρ hwf ihs.1 iht.1 ih
  | fixUnif hc hp _ _ _ _ _ ihs iht iht' ihh ih =>
    exact CEqLabRev.fixUnif hE hW1 (hU hc _) hp ihs.1 iht.1 iht'.1 ihh.1 ih
  | det hc _ hnb _ hdet hnb' _ ih ih' ihe =>
    exact hDet hc _ ih.1 ih.2 (𝓔.has_fx.2 hnb) ih'.1 ih'.2 (𝓔.has_fx.2 hdet) (𝓔.has_fx.2 hnb')
      ihe
  | congInhale _ _ ih => exact CEqRegRev.inhale hE hW1 ih
  | congExhale _ e hdet _ ih => exact CEqRegRev.exhale hE hW1 e hdet ih
  | congObserve _ e hfun _ ih => exact CEqRegRev.observe hE hW1 e hfun ih
  | congNew _ _ ih => exact CEqRegRev.new hE hW1 ih
  | ghostAssnInhale _ r hPP' _ ih =>
    obtain rfl := Assn.ext hPP'
    exact CEqRegRev.refl hE hW1 ih.1
  | ghostAssnExhale _ r hPP' _ ih =>
    obtain rfl := Assn.ext hPP'
    exact CEqRegRev.refl hE hW1 ih.1
  | ghostAssnObserve _ r hPP' _ ih =>
    obtain rfl := Assn.ext hPP'
    exact CEqRegRev.refl hE hW1 ih.1
  | congFork _ hP _ _ ih ih' => exact CEqRegRev.fork hE hW1 hP ih ih'
  | congJoin _ _ ih => exact CEqRegRev.join hE hW1 ih
  | congDetach _ he _ ih => exact CEqRegRev.detach hE hW1 he ih
  | congNewlock _ hR _ ih => exact CEqRegRev.newlock hE hW1 hR ih
  | congAcquire _ _ ih => exact CEqRegRev.acquire hE hW1 ih
  | congRelease _ _ ih => exact CEqRegRev.release hE hW1 ih
  | congDestroy _ _ ih => exact CEqRegRev.destroy hE hW1 ih
  | law hc hl _ _ _ ihT ih ih' =>
    exact hLaw hc _ (hl.mono fun j hj => (ihT j hj).proof_valid) ih.1 ih'.1

section Corollaries

variable {Es : EffSem I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGensRev Es Sg 𝓔)

include hE hI hW1 hW2 hL hSg hG

theorem CDerOnRev.proof_valid_of (E₀ : EqSemRev T) {R : CRuleRev → Prop}
    (hLaw : R .law → E₀.Sat Es 𝓔 Ax false)
    (hK : R .eqEffectReg ∨ R .eqEffectLab → E₀.KeepsEff Es) (hDet : R .det → E₀.DetSound Es)
    (hU : R .fixUnif → E₀.Unif) {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) : j.Valid Es :=
  (CDerOnRev.proof_sound (E₀.pick (EqSemRev.ofSafe T hE hW1)) hE hI hW1 hW2 hL hSg hG
    (fun hc b => by
      cases b with
      | false => exact hLaw hc
      | true => exact EqSemRev.ofSafe_sat hE hW1 Es true) hK
    (fun hc b => by
      cases b with
      | false => exact hDet hc
      | true => exact EqSemRev.ofSafe_detSound hE hW1 Es)
    (fun hc b => by
      cases b with
      | false => exact hU hc
      | true => exact EqSemRev.ofSafe_unif hE hW1) h).proof_valid

theorem CDerRev.proof_sound (E : Bool → EqSemRev T) (hLaw : ∀ b, (E b).Sat Es 𝓔 Ax b)
    (hK : (E false).KeepsEff Es) (hDet : ∀ b, (E b).DetSound Es) (hU : ∀ b, (E b).Unif)
    {j : CJudgRev T 𝓔} (h : CDerRev Sg 𝓔 Ax j) : j.Sem E Es :=
  CDerOnRev.proof_sound E hE hI hW1 hW2 hL hSg hG (fun _ => hLaw) (fun _ => hK) (fun _ => hDet)
    (fun _ => hU) h.toOn

theorem CDerRev.proof_sound_inner (E₀ : EqSemRev T) (hLaw : E₀.Sat Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    (hDet : E₀.DetSound Es) (hU : E₀.Unif) {j : CJudgRev T 𝓔} (h : CDerRev Sg 𝓔 Ax j) :
    j.Sem (E₀.pick (EqSemRev.ofSafe T hE hW1)) Es :=
  CDerRev.proof_sound hE hI hW1 hW2 hL hSg hG (E₀.pick (EqSemRev.ofSafe T hE hW1))
    (fun b => by
      cases b with
      | false => exact hLaw
      | true => exact EqSemRev.ofSafe_sat hE hW1 Es true) hK
    (fun b => by
      cases b with
      | false => exact hDet
      | true => exact EqSemRev.ofSafe_detSound hE hW1 Es)
    (fun b => by
      cases b with
      | false => exact hU
      | true => exact EqSemRev.ofSafe_unif hE hW1) h

end Corollaries

end Ref

end SSA
