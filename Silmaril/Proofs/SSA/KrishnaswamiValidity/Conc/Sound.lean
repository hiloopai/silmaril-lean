module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.Sound.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Sound.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T}

theorem Graded.CJudg.Sem.proof_valid {E : Bool → EqSemD16 T} {Es : EffSemD16 I} {j : Graded.CJudg T 𝓔} (h : j.Sem E Es) :
    j.Valid Es := by
  cases j with
  | reg => exact h
  | lab => exact h
  | eqReg b L r r' P => exact ⟨⟨CEqReg9BA.left (E := E b) h, CEqReg9BA.right (E := E b) h⟩, trivial⟩
  | eqLab b L t t' M => exact ⟨⟨CEqLab9BA.left (E := E b) h, CEqLab9BA.right (E := E b) h⟩, trivial⟩

variable {Sg : SpecsD16 I} {Ax : CAx9BA T}

theorem Graded.CJudg.SemIn.proof_valid {𝒮 : Safety.Moded T Sg} {E : Bool → EqSemD16 T} {Es : EffSemD16 I}
    {j : Graded.CJudg T 𝓔} (h : j.SemIn 𝒮 E Es) (hS : 𝒮.ToSCGraded 𝓔) : j.Valid Es := by
  cases j with
  | reg μ L r P ε => exact ⟨hS _ h.1, h.2⟩
  | lab μ L t M => exact ⟨hS _ h.1, h.2⟩
  | eqReg b L r r' P =>
    exact ⟨⟨CEqReg9BA.left (E := E b) (h hS), CEqReg9BA.right (E := E b) (h hS)⟩, trivial⟩
  | eqLab b L t t' M =>
    exact ⟨⟨CEqLab9BA.left (E := E b) (h hS), CEqLab9BA.right (E := E b) (h hS)⟩, trivial⟩

theorem Graded.CJudg.proof_semIn_sc (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {E : Bool → EqSemD16 T} {Es : EffSemD16 I}
    {j : Graded.CJudg T 𝓔} : j.SemIn (scSafety hE hI hW1 hL hSg) E Es ↔ j.Sem E Es := by
  cases j with
  | reg μ L r P ε => exact and_congr_left' (Graded.CJudg.safeIn_sc hE hI hW1 hL hSg _)
  | lab μ L t M => exact and_congr_left' (Graded.CJudg.safeIn_sc hE hI hW1 hL hSg _)
  | eqReg b L r r' P => exact ⟨fun h => h (Graded.scSafety_toSC hE hI hW1 hL hSg), fun h _ => h⟩
  | eqLab b L t t' M => exact ⟨fun h => h (Graded.scSafety_toSC hE hI hW1 hL hSg), fun h _ => h⟩

theorem Graded.CDerOn.proof_soundIn (𝒮 : Safety.Moded T Sg) (E : Bool → EqSemD16 T) {Es : EffSemD16 I}
    {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Graded.EffGens Es Sg 𝓔)
    (hLaw : ∀ b, R b .law → (E b).SatGraded Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, R b .det → (E b).DetSound9BA Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, R b .roInv → ∀ μ, (𝒮.rel μ).RoInv Es)
    (hSC : R false .eqEffectReg ∨ R false .eqEffectLab → 𝒮.ToSCGraded 𝓔)
    {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j) : j.SemIn 𝒮 E Es := by
  -- the effect of a generator `g` before a continuation
  have gen : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ} {φ : Fx} (g ε : 𝓔.E Γ), (∀ π, 𝓔.pred π g → φ.has π) →
      CEffReg9BA Es L r P (φ.both (𝓔.fx ε)) → CEffReg9BA Es L r P (𝓔.fx (𝓔.seq g ε)) :=
    fun g ε hg h => h.subEff (𝓔.fx_gen g ε hg fun _ hπ => 𝓔.has_fx.2 hπ)
  -- the specification of a fresh action
  have hfr : ∀ f, Sg.fresh f → (Sg.sp f).Valid True := fun f hf a b h hh g w hj => by
    obtain ⟨O, h1, h2, h3⟩ := hSg f a b h hh g w hj
    refine ⟨O, h1, h2, fun o ho => ?_⟩
    obtain ⟨B, x, h', w', e1, e2, e3, e4, e5, e6⟩ := h3 o ho
    exact ⟨B, x, h', w', e1, e2, e3, e4, e5, fun _ => e6 hf⟩
  induction h with
  | stoup _ μ =>
    refine ⟨?_, CEffLab9BA.stoup _⟩
    exact SafeRel.ValidLab.stoup (𝒮.rel μ).ret _
  | fst _ μ _ ih =>
    refine ⟨?_, CEffLab9BA.fst ih.2⟩
    exact SafeRel.ValidLab.fst ih.1
  | snd _ μ _ ih =>
    refine ⟨?_, CEffLab9BA.snd ih.2⟩
    exact SafeRel.ValidLab.snd ih.1
  | pair _ μ _ _ ih ih' =>
    refine ⟨?_, CEffLab9BA.pair ih.2 ih'.2⟩
    exact SafeRel.ValidLab.pair ih.1 ih'.1
  | top _ μ =>
    refine ⟨?_, CEffLab9BA.top⟩
    exact SafeRel.ValidLab.top
  | lam _ μ _ ih =>
    refine ⟨?_, CEffLab9BA.lam ih.2⟩
    exact SafeRel.ValidLab.lam _ ih.1
  | fix _ _ _ ih ih' => exact ⟨SafeRel.ValidLab.fix ((𝒮.rel .part).loop rfl) (𝒮.rel .part).seq ih.1 ih'.1, CEffLab9BA.fix hW1 ih.2 ih'.2⟩
  | sletLab _ μ _ _ ih ih' =>
    refine ⟨?_, CEffLab9BA.slet hW1 ih.2 ih'.2⟩
    exact SafeRel.ValidLab.slet (𝒮.rel μ).seq ih.1 ih'.1
  | subLab _ μ _ hM ih =>
    refine ⟨?_, CEffLab9BA.sub ih.2 hM.sound.1 hM.sound.2⟩
    exact SafeRel.ValidLab.sub ih.1 hM.sound.1
  | narrowLab _ μ _ hL' ih =>
    refine ⟨?_, CEffLab9BA.narrow ih.2 hL'.sound.1 hL'.sound.2⟩
    exact SafeRel.ValidLab.narrow (𝒮.rel μ).cons ih.1 hL'.sound.1
  | meet _ μ _ _ ih ih' =>
    refine ⟨?_, CEffLab9BA.meet ih.2 ih'.2⟩
    exact SafeRel.ValidLab.meet ih.1 ih'.1
  | frameLab _ μ _ F ih =>
    refine ⟨?_, CEffLab9BA.frame hW1 hL ih.2 F⟩
    exact SafeRel.ValidLab.frame (𝒮.rel μ).frame ih.1 F
  | exLab _ μ _ ih =>
    refine ⟨?_, CEffLab9BA.ex hE hW1 ih.2⟩
    exact SafeRel.ValidLab.ex (𝒮.rel μ).forget (𝒮.rel μ).knMono ih.1
  | app _ μ _ v hφ ih =>
    refine ⟨?_, (CEffReg9BA.app ih.2 v).subEff hφ⟩
    exact SafeRel.ValidReg.app ih.1 v
  | let_ _ μ _ ih =>
    refine ⟨?_, CEffReg9BA.let_ (ih.2.subEff (𝓔.fx_wk _))⟩
    exact SafeRel.ValidReg.let_ ih.1
  | letpair _ μ _ ih =>
    refine ⟨?_, CEffReg9BA.letpair (ih.2.subEff ((𝓔.fx_wk _).trans (𝓔.fx_wk _)))⟩
    exact SafeRel.ValidReg.letpair ih.1
  | case _ μ _ _ ih ih' =>
    refine ⟨?_, (CEffReg9BA.case
      (ih.2.subEff ((𝓔.fx_wk _).trans (Fx.both_le_left _ _)))
      (ih'.2.subEff ((𝓔.fx_wk _).trans (Fx.both_le_right _ _)))).subEff (𝓔.fx_join _ _)⟩
    exact SafeRel.ValidReg.case ih.1 ih'.1
  | abort _ μ v =>
    refine ⟨?_, CEffReg9BA.abort v⟩
    exact SafeRel.ValidReg.abort v
  | sletReg _ μ _ _ ih ih' =>
    refine ⟨?_, CEffReg9BA.slet hW1 ih.2 ih'.2⟩
    exact SafeRel.ValidReg.slet (𝒮.rel μ).seq ih.1 ih'.1
  | conseq _ μ _ hP ih =>
    refine ⟨?_, ih.2.conseq hP⟩
    exact SafeRel.ValidReg.conseq ih.1 hP
  | narrowReg _ μ _ hL' ih =>
    refine ⟨?_, ih.2.narrow hL'.sound.1 hL'.sound.2⟩
    exact SafeRel.ValidReg.narrow (𝒮.rel μ).cons ih.1 hL'.sound.1
  | or _ μ _ _ ih ih' =>
    refine ⟨?_, ih.2.or ih'.2⟩
    exact SafeRel.ValidReg.or ih.1 ih'.1
  | bot _ μ =>
    refine ⟨?_, CEffReg9BA.bot⟩
    exact SafeRel.ValidReg.bot
  | frameReg _ μ _ F ih =>
    refine ⟨?_, ih.2.frame hW1 hL F⟩
    exact SafeRel.ValidReg.frame (𝒮.rel μ).frame ih.1 F
  | exReg _ μ _ ih =>
    refine ⟨?_, CEffReg9BA.ex hE hW1 (ih.2.subEff (𝓔.fx_wk _))⟩
    exact SafeRel.ValidReg.ex (𝒮.rel μ).forget (𝒮.rel μ).knMono ih.1
  | op _ μ v e _ ih =>
    refine ⟨?_, (CEffReg9BA.op hW1 hL hI _ (hSg _) v e (g := 𝓔.fx (𝓔.act _ v.lg))
      (fun π hπ γ h hh D hD hhD => hG.act _ v.lg π (𝓔.has_fx.1 hπ) _ _ h hh D
        (supports_mono hD (supports_actD16 v.lg γ)) hhD)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
    exact SafeRel.ValidReg.op ((𝒮.rel μ).op _) v e ih.1
  | opFresh _ μ v e hf _ ih =>
    refine ⟨?_, (CEffReg9BA.opFresh hW1 hL hI _ (hfr _ hf) v e (g := 𝓔.fx (𝓔.act _ v.lg))
      (fun π hπ γ h hh D hD hhD => hG.act _ v.lg π (𝓔.has_fx.1 hπ) _ _ h hh D
        (supports_mono hD (supports_actD16 v.lg γ)) hhD)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
    exact SafeRel.ValidReg.opFresh ((𝒮.rel μ).op _) hf v e ih.1
  | observe _ μ e hf _ ih =>
    refine ⟨?_, (CEffReg9BA.observe hW1 hL e hf (g := 𝓔.fx 𝓔.observe)
      (fun π hπ γ hne h hh D hD hhD => hG.observe π (𝓔.has_fx.1 hπ) _ (hf γ hne) _ h hh D
        (supports_mono hD (supports_observeD16 _ γ)) hhD)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
    exact SafeRel.ValidReg.observe (𝒮.rel μ).observe e hf ih.1
  | fork _ hΦ hent hP _ _ ih ih' =>
    exact ⟨SafeRel.ValidReg.fork ((𝒮.rel .part).fork rfl) hP (ih.1.conseq (hΦ.and_ceil_entails hent)) ih'.1,
      (CEffReg9BA.fork hW1 hP (ih.2.conseq (hΦ.and_ceil_entails hent))
        (ih'.2.subEff (𝓔.fx_wk _))).subEff
        (𝓔.fx_gen _ _ (𝓔.pred_fork) fun π hπ =>
          Fx.has_both.2 ⟨𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).1, 𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).2⟩)⟩
  | join _ _ ih =>
    exact ⟨SafeRel.ValidReg.join ((𝒮.rel .part).join rfl) ih.1, gen _ _ (fun π hπ => (𝓔.not_joinT π _ hπ).elim) CEffReg9BA.none⟩
  | detach _ μ he _ ih =>
    refine ⟨?_, gen _ _ (fun π => 𝓔.pred_detach π _) (CEffReg9BA.detach hW1 he ih.2)⟩
    exact SafeRel.ValidReg.detach (𝒮.rel μ).detach he ih.1
  | newlock _ μ hR hH _ ih =>
    refine ⟨?_, gen _ _ 𝓔.pred_newlock (CEffReg9BA.newlock hW1 hR (ih.2.subEff (𝓔.fx_wk _)))⟩
    exact SafeRel.ValidReg.newlock (𝒮.rel μ).newlock hR hH ih.1
  | acquire _ μ hb _ ih =>
    refine ⟨?_, gen _ _ (fun π hπ => (𝓔.not_acquire π _ hπ).elim) CEffReg9BA.none⟩
    exact SafeRel.ValidReg.acquire (𝒮.rel μ).acquire hb ih.1
  | acquire1 _ μ hb _ ih =>
    refine ⟨?_, gen _ _ (fun π hπ => (𝓔.not_acquire1 π _ hπ).elim) CEffReg9BA.none⟩
    exact SafeRel.ValidReg.acquire (𝒮.rel μ).acquire hb ih.1
  | release _ μ hH _ ih =>
    refine ⟨?_, gen _ _ (fun π => 𝓔.pred_release π _) (CEffReg9BA.release hW1 ih.2)⟩
    exact SafeRel.ValidReg.release (𝒮.rel μ).release hH ih.1
  | destroy _ μ _ ih =>
    refine ⟨?_, gen _ _ (fun π => 𝓔.pred_destroy π _) (CEffReg9BA.destroy hW1 ih.2)⟩
    exact SafeRel.ValidReg.destroy (𝒮.rel μ).destroy ih.1
  | subEffectReg _ μ _ hle ih =>
    refine ⟨?_, ih.2.subEff (𝓔.fx_le hle)⟩
    exact ih.1
  | thenReg _ μ _ δ ih =>
    refine ⟨?_, (ih.2.then_ (𝓔.fx δ)).subEff (𝓔.fx_seq _ _)⟩
    exact SafeRel.ValidReg.then_ (𝒮.rel μ).cons ih.1 _
  | thenLab _ μ _ δ ih =>
    refine ⟨?_, ih.2.then_ (𝓔.fx δ)⟩
    exact SafeRel.ValidLab.then_ (𝒮.rel μ).cons ih.1 (𝓔.fx δ)
  | roInv hc μ _ hro F' F δ ih =>
    refine ⟨?_, (ih.2.roInv hW1 hL hro (𝓔.fx δ)).subEff (𝓔.fx_seq _ _)⟩
    exact hRo _ hc μ ih.1 ih.2 hro (𝓔.fx δ)
  | fixTotal _ ρ hρ hwf _ _ ih ih' =>
    exact ⟨SafeRel.ValidLab.fixT ((𝒮.rel .tot).loopT rfl) (𝒮.rel .tot).seq
      (𝒮.rel .tot).knMono ρ hρ hwf ih.1 ih'.1, CEffLab9BA.fixTotal hE hW1 ρ hρ ih.2 ih'.2⟩
  | forgetLab _ _ ih => exact ⟨𝒮.forgetLab ih.1, ih.2⟩
  | forgetReg _ _ ih => exact ⟨𝒮.forgetReg ih.1, ih.2⟩
  | forkTotal _ hΦ hent hP hH _ _ ih ih' =>
    exact ⟨SafeRel.ValidReg.forkT ((𝒮.rel .tot).forkT rfl) hP hH (ih.1.conseq (hΦ.and_ceil_entails hent)) ih'.1,
      (CEffReg9BA.forkObs hW1 hP (ih.2.conseq (hΦ.and_ceil_entails hent))
        (ih'.2.subEff (𝓔.fx_wk _))).subEff
        (𝓔.fx_gen _ _ (𝓔.pred_fork) fun π hπ =>
          Fx.has_both.2 ⟨𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).1, 𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).2⟩)⟩
  | joinTotal _ hb _ ih =>
    exact ⟨SafeRel.ValidReg.joinT ((𝒮.rel .tot).joinT rfl) hb ih.1,
      gen _ _ (fun π hπ => (𝓔.not_joinT π _ hπ).elim) CEffReg9BA.none⟩
  | eqEffectReg hc μ _ _ _ ih ihe ih' =>
    refine ⟨?_, CEffReg9BA.of_eq hW1 (hK (.inl hc)) (ihe (hSC (.inl hc))) ih'.2⟩
    exact ih.1
  | eqEffectLab hc μ _ hM _ _ ih ihe ih' =>
    refine ⟨?_, CEffLab9BA.of_eq hW1 (hK (.inr hc)) (ihe (hSC (.inr hc))) ih'.2⟩
    exact SafeRel.ValidLab.sub ih.1 fun γ e => (LTyRD16.at_eq_of_set_eq hM γ e).superset
  | reflReg _ _ ih =>
    intro hS
    exact CEqReg9BA.refl hE hW1 (hS _ ih.1)
  | symmReg _ _ ih =>
    intro hS
    exact CEqReg9BA.symm (ih hS)
  | transReg _ _ _ ih ih' =>
    intro hS
    exact CEqReg9BA.trans (ih hS) (ih' hS)
  | eqConseq _ _ hP ih =>
    intro hS
    exact CEqReg9BA.conseq (ih hS) hP
  | eqNarrowReg _ _ hL ih =>
    intro hS
    exact CEqReg9BA.narrow (ih hS) hL.sound.1
  | eqOr _ _ _ ih ih' =>
    intro hS
    exact CEqReg9BA.or (ih hS) (ih' hS)
  | eqEx _ _ ih =>
    intro hS
    exact CEqReg9BA.ex (ih hS)
  | eqBot _ =>
    intro hS
    exact CEqReg9BA.bot
  | eqFrameReg _ _ F ih =>
    intro hS
    exact CEqReg9BA.frame hW1 (ih hS) F
  | effReg _ _ hL ih =>
    intro hS
    exact CEqReg9BA.narrow (ih hS) fun γ e => (LTyRD16.at_eq_of_set_eq hL γ e).subset
  | reflLab _ _ ih =>
    intro hS
    exact CEqLab9BA.refl hE hW1 (hS _ ih.1)
  | symmLab _ _ ih =>
    intro hS
    exact CEqLab9BA.symm (ih hS)
  | transLab _ _ _ ih ih' =>
    intro hS
    exact CEqLab9BA.trans (ih hS) (ih' hS)
  | eqSubLab _ _ hM ih =>
    intro hS
    exact CEqLab9BA.sub (ih hS) hM.sound.1
  | eqNarrowLab _ _ hL ih =>
    intro hS
    exact CEqLab9BA.narrow (ih hS) hL.sound.1
  | eqFrameLab _ _ F ih =>
    intro hS
    exact CEqLab9BA.frame hW1 (ih hS) F
  | effLab _ _ hL hM ih =>
    intro hS
    exact CEqLab9BA.sub (CEqLab9BA.narrow (ih hS) fun γ e => (LTyRD16.at_eq_of_set_eq hL γ e).subset)
      fun γ e => (LTyRD16.at_eq_of_set_eq hM γ e).superset
  | eqMeet _ _ _ ih ih' =>
    intro hS
    exact CEqLab9BA.meet (ih hS) (ih' hS)
  | eqExLab _ _ ih =>
    intro hS
    exact CEqLab9BA.exLab (ih hS)
  | congFst _ _ ih =>
    intro hS
    exact CEqLab9BA.fst (ih hS)
  | congSnd _ _ ih =>
    intro hS
    exact CEqLab9BA.snd (ih hS)
  | congPair _ _ _ ih ih' =>
    intro hS
    exact CEqLab9BA.pair (ih hS) (ih' hS)
  | congLam _ φ _ ih =>
    intro hS
    exact CEqLab9BA.lam φ (ih hS)
  | congFix _ _ _ ih ih' =>
    intro hS
    exact CEqLab9BA.fix (ih hS) (ih' hS)
  | congSletLab _ _ _ ih ih' =>
    intro hS
    exact CEqLab9BA.slet (ih hS) (ih' hS)
  | congApp _ _ v ih =>
    intro hS
    exact CEqReg9BA.app (ih hS) v
  | congLet _ _ ih =>
    intro hS
    exact CEqReg9BA.let_ (ih hS)
  | congLetpair _ _ ih =>
    intro hS
    exact CEqReg9BA.letpair (ih hS)
  | congOp _ v e _ ih =>
    intro hS
    exact CEqReg9BA.op hE hW1 hI hL _ (hSg _) v e (ih hS)
  | congOpFresh _ v e hf _ ih =>
    intro hS
    exact CEqReg9BA.opFresh hE hW1 hI hL _ (hfr _ hf) v e (ih hS)
  | congCase _ _ _ ih ih' =>
    intro hS
    exact CEqReg9BA.case (ih hS) (ih' hS)
  | congSletReg _ _ _ ih ih' =>
    intro hS
    exact CEqReg9BA.slet (ih hS) (ih' hS)
  | andBeta1 _ _ _ ih _ =>
    intro hS
    exact CEqLab9BA.of_eq hE hW1 (hS _ ih.1) fun γ => CTm9BA.den_fst_pair _ _ γ
  | andBeta2 _ _ _ ih _ =>
    intro hS
    exact CEqLab9BA.of_eq hE hW1 (hS _ ih.1) fun γ => CTm9BA.den_snd_pair _ _ γ
  | andEta _ _ _ ih _ =>
    intro hS
    exact CEqLab9BA.of_eq hE hW1 (hS _ ih.1) fun γ => CTm9BA.den_pair_eta _ γ
  | topEta _ _ _ ih _ =>
    intro hS
    exact CEqLab9BA.of_eq hE hW1 (hS _ ih.1) fun γ => CTm9BA.den_top_eta _ .top γ
  | arrEta _ _ _ ih _ =>
    intro hS
    exact CEqLab9BA.of_eq hE hW1 (hS _ ih.1) fun γ => CTm9BA.den_lam_eta _ γ
  | stoupBetaLab _ _ _ ih _ =>
    intro hS
    exact CEqLab9BA.of_eq hE hW1 (hS _ ih.1) fun γ => CTm9BA.den_slet_beta _ _ γ
  | @arrBeta _ _ _ _ _ _ _ _ _ _ r v _ _ ih _ =>
    intro hS
    exact CEqReg9BA.of_eq hE hW1 (hS _ ih.1) fun γ _ => CTm9BA.den_app_lam r v γ
  | @letBeta _ _ _ _ _ _ _ _ _ _ r v _ _ ih _ =>
    intro hS
    exact CEqReg9BA.of_eq hE hW1 (hS _ ih.1) fun γ _ => CTm9BA.den_let_beta r v γ
  | @prodBeta _ _ _ _ _ _ _ _ _ _ _ r v w _ _ ih _ =>
    intro hS
    exact CEqReg9BA.of_eq hE hW1 (hS _ ih.1) fun γ _ => CTm9BA.den_pair_beta r v w γ
  | @prodEta _ _ _ _ _ _ _ _ _ _ _ r v _ _ ih _ =>
    intro hS
    exact CEqReg9BA.of_eq hE hW1 (hS _ ih.1) fun γ _ => CTm9BA.den_letpair_eta r v γ
  | @sumBetaL _ _ _ _ _ _ _ _ _ _ _ v r₁ r₂ _ _ ih _ =>
    intro hS
    exact CEqReg9BA.of_eq hE hW1 (hS _ ih.1) fun γ _ => CTm9BA.den_case_inl v r₁ r₂ γ
  | @sumBetaR _ _ _ _ _ _ _ _ _ _ _ v r₁ r₂ _ _ ih _ =>
    intro hS
    exact CEqReg9BA.of_eq hE hW1 (hS _ ih.1) fun γ _ => CTm9BA.den_case_inr v r₁ r₂ γ
  | @sumEta _ _ _ _ _ _ _ _ _ _ _ v r _ _ ih _ =>
    intro hS
    exact CEqReg9BA.of_eq hE hW1 (hS _ ih.1) fun γ _ => CTm9BA.den_case_eta v r γ
  | @stoupBetaReg _ _ _ _ _ _ _ _ _ _ t r _ _ ih _ =>
    intro hS
    exact CEqReg9BA.of_eq hE hW1 (hS _ ih.1) fun γ _ => CTm9BA.den_slet_beta t r γ
  | @zeroEta _ _ _ _ _ _ _ _ _ r r' u _ _ ih _ =>
    intro hS
    exact CEqReg9BA.of_eq hE hW1 (hS _ ih.1) fun γ _ => CTm9BA.den_zero_eta u r r' γ
  | rewrite _ r hvw _ _ ih _ =>
    intro hS
    exact CEqReg9BA.of_eq hE hW1 (hS _ ih.1) fun γ hne => CTm9BA.den_rewrite r (hvw γ hne)
  | fixBeta _ _ _ ih _ =>
    intro hS
    exact CEqLab9BA.of_eq hE hW1 (hS _ ih.1) fun γ => CTm9BA.den_fix_beta _ _ γ
  | fixNat _ _ _ ih _ =>
    intro hS
    exact CEqLab9BA.of_eq hE hW1 (hS _ ih.1) fun γ => CTm9BA.den_fix_nat _ _ _ γ
  | fixDiag _ _ _ ih _ =>
    intro hS
    exact CEqLab9BA.of_eq hE hW1 (hS _ ih.1) fun γ => CTm9BA.den_fix_diag _ _ γ
  | fixUnique _ ρ hρ hwf _ _ _ ihs iht ih =>
    intro hS
    exact CEqLab9BA.fixUnique hE hW1 ρ hρ hwf (hS _ ihs.1) (hS _ iht.1) (ih hS)
  | fixUnif hc hp _ _ _ _ _ ihs iht iht' ihh ih =>
    intro hS
    exact CEqLab9BA.fixUnif hE hW1 (hU _ hc) hp (hS _ ihs.1) (hS _ iht.1) (hS _ iht'.1) (hS _ ihh.1) (ih hS)
  | fixUnifN hc hp hk _ _ _ _ _ ihs iht iht' ihh ih =>
    intro hS
    exact CEqLab9BA.fixUnifN hE hW1 (hUN _ hc) hp hk (hS _ ihs.1) (hS _ iht.1) (hS _ iht'.1) (hS _ ihh.1) (ih hS)
  | det hc _ hnb _ hdet hnb' _ ih ih' ihe =>
    intro hS
    exact hDet _ hc (hS _ ih.1) ih.2 (𝓔.has_fx.2 hnb) (hS _ ih'.1) ih'.2 (𝓔.has_fx.2 hdet) (𝓔.has_fx.2 hnb')
      (ihe hS)
  | congObserve _ e hfun _ ih =>
    intro hS
    exact CEqReg9BA.observe hE hW1 e hfun (ih hS)
  | ghostAssnObserve _ r hPP' _ ih =>
    intro hS
    obtain rfl := AssnD16.ext hPP'
    exact CEqReg9BA.refl hE hW1 (hS _ ih.1)
  | congFork _ hΦ hent hP _ _ ih ih' =>
    intro hS
    exact CEqReg9BA.fork hE hW1 hP ((ih hS).conseq (hΦ.and_ceil_entails hent)) (ih' hS)
  | congJoin _ _ ih =>
    intro hS
    exact CEqReg9BA.join hE hW1 (ih hS)
  | congDetach _ he _ ih =>
    intro hS
    exact CEqReg9BA.detach hE hW1 he (ih hS)
  | congNewlock _ hR _ ih =>
    intro hS
    exact CEqReg9BA.newlock hE hW1 hR (ih hS)
  | congAcquire _ _ ih =>
    intro hS
    exact CEqReg9BA.acquire hE hW1 (ih hS)
  | congRelease _ _ ih =>
    intro hS
    exact CEqReg9BA.release hE hW1 (ih hS)
  | congDestroy _ _ ih =>
    intro hS
    exact CEqReg9BA.destroy hE hW1 (ih hS)
  | law hc hl _ _ _ ihT ih ih' =>
    intro hS
    exact hLaw _ hc (hl.mono fun j hj => (ihT j hj).proof_valid hS) (hS _ ih.1) (hS _ ih'.1)

theorem Graded.CDerOn.proof_sound (E : Bool → EqSemD16 T) {Es : EffSemD16 I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Graded.EffGens Es Sg 𝓔)
    (hLaw : ∀ b, R b .law → (E b).SatGraded Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, R b .det → (E b).DetSound9BA Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j) : j.Sem E Es :=
  (Graded.CJudg.proof_semIn_sc hE hI hW1 hL hSg).1
    (Graded.CDerOn.proof_soundIn (scSafety hE hI hW1 hL hSg) E hE hI hW1 hL hSg hG hLaw hK hDet hU hUN
      (fun _ _ μ => by
        cases μ with
        | part => exact scPart_roInv hW1
        | tot => exact scTot_roInv hW1)
      (fun _ => Graded.scSafety_toSC hE hI hW1 hL hSg) h)

section Corollaries

variable {Es : EffSemD16 I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Graded.EffGens Es Sg 𝓔)

include hE hI hW1 hL hSg hG

theorem Graded.CDerOn.proof_valid {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab)
    {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j) : j.Valid Es :=
  (Graded.CDerOn.proof_sound (fun _ => EqSemD16.ofSafe T hE hW1) hE hI hW1 hL hSg hG
    (fun b _ => EqSemD16.ofSafe_satGraded hE hW1 Es b) (fun h => (h.elim hR hR').elim)
    (fun _ _ => EqSemD16.ofSafe_detSound9BA hE hW1 Es) (fun _ _ => EqSemD16.ofSafe_unif hE hW1)
    (fun _ _ => EqSemD16.Unif.unifN (EqSemD16.ofSafe_unif hE hW1)) h).proof_valid

theorem Graded.CDerOn.proof_valid_of (E₀ : EqSemD16 T) {R : Bool → CRuleD16 → Prop}
    (hLaw : R false .law → E₀.SatGraded Es 𝓔 Ax false)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → E₀.KeepsEff Es)
    (hDet : R false .det → E₀.DetSound9BA Es) (hU : R false .fixUnif → E₀.Unif)
    (hUN : R false .fixUnifN → E₀.UnifN) {j : Graded.CJudg T 𝓔}
    (h : Graded.CDerOn Sg 𝓔 Ax R j) : j.Valid Es :=
  (Graded.CDerOn.proof_sound (E₀.pick (EqSemD16.ofSafe T hE hW1)) hE hI hW1 hL hSg hG
    (fun b hc => by
      cases b with
      | false => exact hLaw hc
      | true => exact EqSemD16.ofSafe_satGraded hE hW1 Es true) hK
    (fun b hc => by
      cases b with
      | false => exact hDet hc
      | true => exact EqSemD16.ofSafe_detSound9BA hE hW1 Es)
    (fun b hc => by
      cases b with
      | false => exact hU hc
      | true => exact EqSemD16.ofSafe_unif hE hW1)
    (fun b hc => by
      cases b with
      | false => exact hUN hc
      | true => exact EqSemD16.Unif.unifN (EqSemD16.ofSafe_unif hE hW1)) h).proof_valid

theorem Graded.CDer.proof_sound (E : Bool → EqSemD16 T) (hLaw : ∀ b, (E b).SatGraded Es 𝓔 Ax b)
    (hK : (E false).KeepsEff Es) (hDet : ∀ b, (E b).DetSound9BA Es) (hU : ∀ b, (E b).Unif)
    {j : Graded.CJudg T 𝓔} (h : Graded.CDer Sg 𝓔 Ax j) : j.Sem E Es :=
  Graded.CDerOn.proof_sound E hE hI hW1 hL hSg hG (fun b _ => hLaw b) (fun _ => hK) (fun b _ => hDet b)
    (fun b _ => hU b) (fun b _ => EqSemD16.Unif.unifN (hU b)) h.toOn

theorem Graded.CDer.proof_sound_inner (E₀ : EqSemD16 T) (hLaw : E₀.SatGraded Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    (hDet : E₀.DetSound9BA Es) (hU : E₀.Unif) {j : Graded.CJudg T 𝓔} (h : Graded.CDer Sg 𝓔 Ax j) :
    j.Sem (E₀.pick (EqSemD16.ofSafe T hE hW1)) Es :=
  Graded.CDer.proof_sound hE hI hW1 hL hSg hG (E₀.pick (EqSemD16.ofSafe T hE hW1))
    (fun b => by
      cases b with
      | false => exact hLaw
      | true => exact EqSemD16.ofSafe_satGraded hE hW1 Es true) hK
    (fun b => by
      cases b with
      | false => exact hDet
      | true => exact EqSemD16.ofSafe_detSound9BA hE hW1 Es)
    (fun b => by
      cases b with
      | false => exact hU
      | true => exact EqSemD16.ofSafe_unif hE hW1) h

end Corollaries

end Ref

end SSA
