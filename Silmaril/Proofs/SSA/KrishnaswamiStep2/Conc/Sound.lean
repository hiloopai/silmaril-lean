module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.Sound.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Sound.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

theorem CJudg.SemSeg.proof_valid {E : Bool → EqSem T} {Es : EffSem I} {j : CJudg T 𝓔} (h : j.SemSeg E Es) :
    j.ValidSeg Es := by
  cases j with
  | reg => exact h
  | lab => exact h
  | eqReg b L r r' P => exact ⟨⟨CEqReg.left (E := E b) h, CEqReg.right (E := E b) h⟩, trivial⟩
  | eqLab b L t t' M => exact ⟨⟨CEqLab.left (E := E b) h, CEqLab.right (E := E b) h⟩, trivial⟩

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CJudg.SemInSeg.proof_valid {𝒮 : Specified.Ref.Safety.Moded T Sg.lift} {E : Bool → EqSem T} {Es : EffSem I}
    {j : CJudg T 𝓔} (h : j.SemInSeg 𝒮 E Es) (hS : Safety.Moded.ToSC 𝒮 𝓔) : j.ValidSeg Es := by
  cases j with
  | reg μ L r P ε => exact ⟨hS _ h.1, h.2⟩
  | lab μ L t M => exact ⟨hS _ h.1, h.2⟩
  | eqReg b L r r' P =>
    exact ⟨⟨CEqReg.left (E := E b) (h hS), CEqReg.right (E := E b) (h hS)⟩, trivial⟩
  | eqLab b L t t' M =>
    exact ⟨⟨CEqLab.left (E := E b) (h hS), CEqLab.right (E := E b) (h hS)⟩, trivial⟩

theorem CJudg.SemInSeg.proof_tySafe {𝒮 : Specified.Ref.Safety.Moded T Sg.lift} {E : Bool → EqSem T} {Es : EffSem I}
    {j : CJudg T 𝓔} (h : j.SemInSeg 𝒮 E Es) : j.TySafeIn 𝒮 := by
  cases j with
  | reg => exact h.1
  | lab => exact h.1
  | eqReg => exact trivial
  | eqLab => exact trivial

theorem CJudg.proof_semInSeg_sc (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {E : Bool → EqSem T} {Es : EffSem I}
    {j : CJudg T 𝓔} : j.SemInSeg (Specified.Ref.scSafety hE hI hW1 hL hSg) E Es ↔ j.SemSeg E Es := by
  cases j with
  | reg μ L r P ε => exact and_congr_left' (CJudg.safeIn_sc hE hI hW1 hL hSg _)
  | lab μ L t M => exact and_congr_left' (CJudg.safeIn_sc hE hI hW1 hL hSg _)
  | eqReg b L r r' P => exact ⟨fun h => h (scSafety_toSC hE hI hW1 hL hSg), fun h _ => h⟩
  | eqLab b L t t' M => exact ⟨fun h => h (scSafety_toSC hE hI hW1 hL hSg), fun h _ => h⟩

theorem CDerOn.proof_soundIn_seg (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → EqSem T) {Es : EffSem I}
    {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, R b .law → SC.EqSem.Sat (E b) Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, R b .det → (E b).DetSound Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, R b .roInv → ∀ μ, (𝒮.rel μ).RoInvAt Es μ)
    (hSC : R false .eqEffectReg ∨ R false .eqEffectLab → Safety.Moded.ToSC 𝒮 𝓔)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SemInSeg 𝒮 E Es := by
  -- the effect of a generator `g` before a continuation
  have gen : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg}
      {P : CAssn T Γ} {φ : Fx} (g ε : 𝓔.E Γ), (∀ π, 𝓔.pred π g → φ.has π) →
      CEffReg Es L r P (φ.both (𝓔.fx ε)) → CEffReg Es L r P (𝓔.fx (𝓔.seq g ε)) :=
    fun g ε hg h => h.subEff (𝓔.fx_gen g ε hg fun _ hπ => 𝓔.has_fx.2 hπ)
  -- the specification of a fresh action
  have hfr : ∀ f, Sg.fresh f → (Sg.sp f).Valid True := fun f hf a b h hh g w hj => by
    obtain ⟨O, h1, h2, h3⟩ := hSg f a b h hh g w hj
    refine ⟨O, h1, h2, fun o ho => ?_⟩
    obtain ⟨B, x, h', w', e1, e2, e3, e4, e5, e6⟩ := h3 o ho
    exact ⟨B, x, h', w', e1, e2, e3, e4, e5, fun _ => e6 hf⟩
  refine CDerOn.induction_step (motive := fun j => j.SemInSeg 𝒮 E Es) (fun c j hc hs => ?_) h
  replace hs := hs.mono fun _ hj => hj.2
  -- the safety clause of the conclusion: the safety half at one step (`CStep.safeIn`), but for
  -- `ro-inv`, which reads the effect clause of its premise, and for the two rules `eq-effect`
  have hsafe : j.TySafeIn 𝒮 := by
    by_cases hro : c = .roInv
    · subst hro
      cases hs with
      | roInv μ ih hro F' F hlf δ => exact hRo _ hc μ ih.1 ih.2 hro hlf (𝓔.fx δ)
    by_cases hee : c = .eqEffectReg
    · subst hee
      cases hs with
      | eqEffectReg _ ih _ _ => exact ih.1
    by_cases hee' : c = .eqEffectLab
    · subst hee'
      cases hs with
      | eqEffectLab _ ih hM _ _ =>
        exact SafeRel.ValidLab.sub ih.1 fun γ e => (LTyR.at_eq_of_set_eq hM γ e).superset
    exact CStep.safeIn 𝒮 hro hee hee' (fun _ hj => hj.proof_tySafe) hs
  -- the effect clause of a typing, and the equations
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
  | roInv _ ih hro _ _ _ δ =>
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
    exact ⟨hsafe, CEffReg.of_eq hW1 (hK (.inl hc)) (ihe (hSC (.inl hc))) ih'.2⟩
  | eqEffectLab _ _ _ ihe ih' =>
    exact ⟨hsafe, CEffLab.of_eq hW1 (hK (.inr hc)) (ihe (hSC (.inr hc))) ih'.2⟩
  | reflReg ih =>
    intro hS
    exact CEqReg.refl hE hW1 (hS _ ih.1)
  | symmReg ih =>
    intro hS
    exact CEqReg.symm (ih hS)
  | transReg ih ih' =>
    intro hS
    exact CEqReg.trans (ih hS) (ih' hS)
  | eqConseq ih hP =>
    intro hS
    exact CEqReg.conseq (ih hS) hP
  | eqNarrowReg ih hL =>
    intro hS
    exact CEqReg.narrow (ih hS) hL.sound.1
  | eqOr ih ih' =>
    intro hS
    exact CEqReg.or (ih hS) (ih' hS)
  | eqEx ih =>
    intro hS
    exact CEqReg.ex (ih hS)
  | eqBot =>
    intro hS
    exact CEqReg.bot
  | eqFrameReg ih F =>
    intro hS
    exact CEqReg.frame hW1 (ih hS) F
  | effReg ih hL =>
    intro hS
    exact CEqReg.narrow (ih hS) fun γ e => (LTyR.at_eq_of_set_eq hL γ e).subset
  | reflLab ih =>
    intro hS
    exact CEqLab.refl hE hW1 (hS _ ih.1)
  | symmLab ih =>
    intro hS
    exact CEqLab.symm (ih hS)
  | transLab ih ih' =>
    intro hS
    exact CEqLab.trans (ih hS) (ih' hS)
  | eqSubLab ih hM =>
    intro hS
    exact CEqLab.sub (ih hS) hM.sound.1
  | eqNarrowLab ih hL =>
    intro hS
    exact CEqLab.narrow (ih hS) hL.sound.1
  | eqFrameLab ih F =>
    intro hS
    exact CEqLab.frame hW1 (ih hS) F
  | effLab ih hL hM =>
    intro hS
    exact CEqLab.sub (CEqLab.narrow (ih hS) fun γ e => (LTyR.at_eq_of_set_eq hL γ e).subset)
      fun γ e => (LTyR.at_eq_of_set_eq hM γ e).superset
  | eqMeet ih ih' =>
    intro hS
    exact CEqLab.meet (ih hS) (ih' hS)
  | eqExLab ih =>
    intro hS
    exact CEqLab.exLab (ih hS)
  | congFst ih =>
    intro hS
    exact CEqLab.fst (ih hS)
  | congSnd ih =>
    intro hS
    exact CEqLab.snd (ih hS)
  | congPair ih ih' =>
    intro hS
    exact CEqLab.pair (ih hS) (ih' hS)
  | congLam φ ih =>
    intro hS
    exact CEqLab.lam φ (ih hS)
  | congFix ih ih' =>
    intro hS
    exact CEqLab.fix (ih hS) (ih' hS)
  | congSletLab ih ih' =>
    intro hS
    exact CEqLab.slet (ih hS) (ih' hS)
  | congApp ih v =>
    intro hS
    exact CEqReg.app (ih hS) v
  | congLet ih =>
    intro hS
    exact CEqReg.let_ (ih hS)
  | congLetpair ih =>
    intro hS
    exact CEqReg.letpair (ih hS)
  | congOp _ v e _ hex ih =>
    intro hS
    exact CEqReg.op hE hW1 hI hL _ (hSg _) v e ((ih hS).conseq (Spec.lift_post_entails hex))
  | congOpFresh _ v e hf _ hex ih =>
    intro hS
    exact CEqReg.opFresh hE hW1 hI hL _ (hfr _ hf) v e
      ((ih hS).conseq (Spec.lift_post_entails_fresh hex))
  | congCase ih ih' =>
    intro hS
    exact CEqReg.case (ih hS) (ih' hS)
  | congSletReg ih ih' =>
    intro hS
    exact CEqReg.slet (ih hS) (ih' hS)
  | andBeta1 ih _ =>
    intro hS
    exact CEqLab.of_eq hE hW1 (hS _ ih.1) fun γ => CTm.den_fst_pair _ _ γ
  | andBeta2 ih _ =>
    intro hS
    exact CEqLab.of_eq hE hW1 (hS _ ih.1) fun γ => CTm.den_snd_pair _ _ γ
  | andEta ih _ =>
    intro hS
    exact CEqLab.of_eq hE hW1 (hS _ ih.1) fun γ => CTm.den_pair_eta _ γ
  | topEta ih _ =>
    intro hS
    exact CEqLab.of_eq hE hW1 (hS _ ih.1) fun γ => CTm.den_top_eta _ .top γ
  | arrEta ih _ =>
    intro hS
    exact CEqLab.of_eq hE hW1 (hS _ ih.1) fun γ => CTm.den_lam_eta _ γ
  | stoupBetaLab ih _ =>
    intro hS
    exact CEqLab.of_eq hE hW1 (hS _ ih.1) fun γ => CTm.den_slet_beta _ _ γ
  | @arrBeta _ _ _ _ _ _ _ _ _ r v ih _ =>
    intro hS
    exact CEqReg.of_eq hE hW1 (hS _ ih.1) fun γ _ => CTm.den_app_lam r v γ
  | @letBeta _ _ _ _ _ _ _ _ _ r v ih _ =>
    intro hS
    exact CEqReg.of_eq hE hW1 (hS _ ih.1) fun γ _ => CTm.den_let_beta r v γ
  | @prodBeta _ _ _ _ _ _ _ _ _ _ r v w ih _ =>
    intro hS
    exact CEqReg.of_eq hE hW1 (hS _ ih.1) fun γ _ => CTm.den_pair_beta r v w γ
  | @prodEta _ _ _ _ _ _ _ _ _ _ r v ih _ =>
    intro hS
    exact CEqReg.of_eq hE hW1 (hS _ ih.1) fun γ _ => CTm.den_letpair_eta r v γ
  | @sumBetaL _ _ _ _ _ _ _ _ _ _ v r₁ r₂ ih _ =>
    intro hS
    exact CEqReg.of_eq hE hW1 (hS _ ih.1) fun γ _ => CTm.den_case_inl v r₁ r₂ γ
  | @sumBetaR _ _ _ _ _ _ _ _ _ _ v r₁ r₂ ih _ =>
    intro hS
    exact CEqReg.of_eq hE hW1 (hS _ ih.1) fun γ _ => CTm.den_case_inr v r₁ r₂ γ
  | @sumEta _ _ _ _ _ _ _ _ _ _ v r ih _ =>
    intro hS
    exact CEqReg.of_eq hE hW1 (hS _ ih.1) fun γ _ => CTm.den_case_eta v r γ
  | @stoupBetaReg _ _ _ _ _ _ _ _ _ t r ih _ =>
    intro hS
    exact CEqReg.of_eq hE hW1 (hS _ ih.1) fun γ _ => CTm.den_slet_beta t r γ
  | @zeroEta _ _ _ _ _ _ _ _ r r' u ih _ =>
    intro hS
    exact CEqReg.of_eq hE hW1 (hS _ ih.1) fun γ _ => CTm.den_zero_eta u r r' γ
  | rewrite r hvw ih _ =>
    intro hS
    exact CEqReg.of_eq hE hW1 (hS _ ih.1) fun γ hne => CTm.den_rewrite r (hvw γ hne)
  | fixBeta ih _ =>
    intro hS
    exact CEqLab.of_eq hE hW1 (hS _ ih.1) fun γ => CTm.den_fix_beta _ _ γ
  | fixNat ih _ =>
    intro hS
    exact CEqLab.of_eq hE hW1 (hS _ ih.1) fun γ => CTm.den_fix_nat _ _ _ γ
  | fixDiag ih _ =>
    intro hS
    exact CEqLab.of_eq hE hW1 (hS _ ih.1) fun γ => CTm.den_fix_diag _ _ γ
  | fixUnique ρ hρ hwf ihs iht ih =>
    intro hS
    exact CEqLab.fixUnique hE hW1 ρ hρ hwf (hS _ ihs.1) (hS _ iht.1) (ih hS)
  | fixUnif hp ihs iht iht' ihh ih =>
    intro hS
    exact CEqLab.fixUnif hE hW1 (hU _ hc) hp (hS _ ihs.1) (hS _ iht.1) (hS _ iht'.1) (hS _ ihh.1)
      (ih hS)
  | fixUnifN hp hk ihs iht iht' ihh ih =>
    intro hS
    exact CEqLab.fixUnifN hE hW1 (hUN _ hc) hp hk (hS _ ihs.1) (hS _ iht.1) (hS _ iht'.1)
      (hS _ ihh.1) (ih hS)
  | det ih hnb ih' hdet hnb' ihe =>
    intro hS
    exact hDet _ hc (hS _ ih.1) ih.2 (𝓔.has_fx.2 hnb) (hS _ ih'.1) ih'.2 (𝓔.has_fx.2 hdet)
      (𝓔.has_fx.2 hnb')
      (ihe hS)
  | congObserve e hfun hobs ih =>
    intro hS
    exact CEqReg.observe hE hW1 e hfun hobs (ih hS)
  | ghostAssnObserve r hPP' ih =>
    intro hS
    obtain rfl := Assn.ext hPP'
    exact CEqReg.refl hE hW1 (hS _ ih.1)
  | congFork hΦ hent hP ih ih' =>
    intro hS
    exact CEqReg.fork hE hW1 hP ((ih hS).conseq (hΦ.and_ceil_entails hent)) (ih' hS)
  | congJoin ih =>
    intro hS
    exact CEqReg.join hE hW1 (ih hS)
  | congDetach he ih =>
    intro hS
    exact CEqReg.detach hE hW1 he (ih hS)
  | congNewlock hR ih =>
    intro hS
    exact CEqReg.newlock hE hW1 hR (ih hS)
  | congAcquire ih =>
    intro hS
    exact CEqReg.acquire hE hW1 (ih hS)
  | congRelease ih =>
    intro hS
    exact CEqReg.release hE hW1 (ih hS)
  | congDestroy ih =>
    intro hS
    exact CEqReg.destroy hE hW1 (ih hS)
  | law hl ihT ih ih' =>
    intro hS
    exact hLaw _ hc (hl.mono fun j hj => (ihT j hj).proof_valid hS) (hS _ ih.1) (hS _ ih'.1)

theorem CDerOn.proof_sound_seg (E : Bool → EqSem T) {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, R b .law → SC.EqSem.Sat (E b) Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, R b .det → (E b).DetSound Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SemSeg E Es :=
  (CJudg.proof_semInSeg_sc hE hI hW1 hL hSg).1
    (CDerOn.proof_soundIn_seg (Specified.Ref.scSafety hE hI hW1 hL hSg) E hE hI hW1 hL hSg hG hA1 hLaw hK hDet hU hUN
      (fun _ _ μ => by
        cases μ with
        | part => exact SafeRel.RoInv.toAt (scPart_roInv hW1) _
        | tot => exact SafeRel.RoInv.toAt (scTot_roInv hW1) _)
      (fun _ => scSafety_toSC hE hI hW1 hL hSg) h)

section Corollaries

variable {Es : EffSem I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : SC.EffGens Es Sg 𝓔)

include hE hI hW1 hL hSg hG

theorem CDerOn.proof_valid_seg {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.ValidSeg Es :=
  (CDerOn.proof_sound_seg (fun _ => EqSem.ofSafe T hE hW1) hE hI hW1 hL hSg hG hA1
    (fun b _ => SC.EqSem.ofSafe_sat hE hW1 Es b) (fun h => (h.elim hR hR').elim)
    (fun _ _ => EqSem.ofSafe_detSound hE hW1 Es) (fun _ _ => EqSem.ofSafe_unif hE hW1)
    (fun _ _ => EqSem.Unif.unifN (EqSem.ofSafe_unif hE hW1)) h).proof_valid

theorem CDerOn.proof_valid_of_seg (E₀ : EqSem T) {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R false .law → SC.EqSem.Sat E₀ Es 𝓔 Ax false)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → E₀.KeepsEff Es)
    (hDet : R false .det → E₀.DetSound Es) (hU : R false .fixUnif → E₀.Unif)
    (hUN : R false .fixUnifN → E₀.UnifN) {j : CJudg T 𝓔}
    (h : CDerOn Sg.lift 𝓔 Ax R j) : j.ValidSeg Es :=
  (CDerOn.proof_sound_seg (E₀.pick (EqSem.ofSafe T hE hW1)) hE hI hW1 hL hSg hG hA1
    (fun b hc => by
      cases b with
      | false => exact hLaw hc
      | true => exact SC.EqSem.ofSafe_sat hE hW1 Es true) hK
    (fun b hc => by
      cases b with
      | false => exact hDet hc
      | true => exact EqSem.ofSafe_detSound hE hW1 Es)
    (fun b hc => by
      cases b with
      | false => exact hU hc
      | true => exact EqSem.ofSafe_unif hE hW1)
    (fun b hc => by
      cases b with
      | false => exact hUN hc
      | true => exact EqSem.Unif.unifN (EqSem.ofSafe_unif hE hW1)) h).proof_valid

theorem CDer.proof_sound_seg (E : Bool → EqSem T) (hA1 : 𝓔.NoAcquire1)
    (hLaw : ∀ b, SC.EqSem.Sat (E b) Es 𝓔 Ax b)
    (hK : (E false).KeepsEff Es) (hDet : ∀ b, (E b).DetSound Es) (hU : ∀ b, (E b).Unif)
    {j : CJudg T 𝓔} (h : CDer Sg.lift 𝓔 Ax j) : j.SemSeg E Es :=
  CDerOn.proof_sound_seg E hE hI hW1 hL hSg hG (fun _ _ => hA1) (fun b _ => hLaw b) (fun _ => hK)
    (fun b _ => hDet b)
    (fun b _ => hU b) (fun b _ => EqSem.Unif.unifN (hU b)) h.toOn

theorem CDer.proof_sound_inner_seg (E₀ : EqSem T) (hA1 : 𝓔.NoAcquire1)
    (hLaw : SC.EqSem.Sat E₀ Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    (hDet : E₀.DetSound Es) (hU : E₀.Unif) {j : CJudg T 𝓔} (h : CDer Sg.lift 𝓔 Ax j) :
    j.SemSeg (E₀.pick (EqSem.ofSafe T hE hW1)) Es :=
  CDer.proof_sound_seg hE hI hW1 hL hSg hG (E₀.pick (EqSem.ofSafe T hE hW1)) hA1
    (fun b => by
      cases b with
      | false => exact hLaw
      | true => exact SC.EqSem.ofSafe_sat hE hW1 Es true) hK
    (fun b => by
      cases b with
      | false => exact hDet
      | true => exact EqSem.ofSafe_detSound hE hW1 Es)
    (fun b => by
      cases b with
      | false => exact hU
      | true => exact EqSem.ofSafe_unif hE hW1) h

end Corollaries

end Ref

end SSA.Vff77e904
