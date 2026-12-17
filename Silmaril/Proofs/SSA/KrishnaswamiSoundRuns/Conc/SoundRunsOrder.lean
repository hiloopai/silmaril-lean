module

public import Silmaril.SSA.KrishnaswamiSoundRuns.Conc.SoundRunsOrder.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundRunsOrder.lean
   Revision 91606423ed9193770e48350c67aa21fd6071f21c.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-sound-runs.md. -/

public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

theorem _root_.SSA.Designated.Ref.CJudg.SemOrder.proof_sr_validOrder {E : Bool → EqSemRuns T} {j : CJudg T 𝓔}
    (h : j.SemOrder E) : j.ValidOrder := by
  cases j with
  | reg => exact h
  | lab => exact h
  | eqReg b L r r' P =>
    exact ⟨⟨CEqRegRuns.left (E := E b) h, CEqRegRuns.right (E := E b) h⟩, trivial⟩
  | eqLab b L t t' M =>
    exact ⟨⟨CEqLabRuns.left (E := E b) h, CEqLabRuns.right (E := E b) h⟩, trivial⟩

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem _root_.SSA.Designated.Ref.CJudg.SemInOrder.proof_sr_validOrder
    {𝒮 : Specified.Ref.Safety.Moded T Sg.lift} {E : Bool → EqSemRuns T}
    {j : CJudg T 𝓔} (h : j.SemInOrder 𝒮 E) (hS : 𝒮.ToRuns 𝓔) : j.ValidOrder := by
  cases j with
  | reg μ L r P ε => exact ⟨hS _ h.1, h.2⟩
  | lab μ L t M => exact ⟨hS _ h.1, h.2⟩
  | eqReg b L r r' P =>
    exact ⟨⟨CEqRegRuns.left (E := E b) h, CEqRegRuns.right (E := E b) h⟩, trivial⟩
  | eqLab b L t t' M =>
    exact ⟨⟨CEqLabRuns.left (E := E b) h, CEqLabRuns.right (E := E b) h⟩, trivial⟩

theorem _root_.SSA.Designated.Ref.CJudg.SemInOrder.proof_sr_tySafe
    {𝒮 : Specified.Ref.Safety.Moded T Sg.lift} {E : Bool → EqSemRuns T}
    {j : CJudg T 𝓔} (h : j.SemInOrder 𝒮 E) : Lockset.Ref.CJudg.TySafeIn 𝒮 j := by
  cases j with
  | reg => exact h.1
  | lab => exact h.1
  | eqReg => exact trivial
  | eqLab => exact trivial

theorem _root_.SSA.Designated.Ref.CJudg.proof_sr_semInOrder_scRuns
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {E : Bool → EqSemRuns T} {j : CJudg T 𝓔} :
    j.SemInOrder (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) E ↔ j.SemOrder E := by
  cases j with
  | reg μ L r P ε => exact and_congr_left' (CJudg.safeIn_scRuns hE hI hW1 hL hSg _)
  | lab μ L t M => exact and_congr_left' (CJudg.safeIn_scRuns hE hI hW1 hL hSg _)
  | eqReg b L r r' P => exact Iff.rfl
  | eqLab b L t t' M => exact Iff.rfl

section RoInv

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}

theorem _root_.SSA.Designated.SC.CEffRegR.proof_sr_roInv (hW1 : NomSepAlg.W1 𝔸 W) {P F' F : CAssn T Γ}
    {r : CTm T Γ ξ l .reg} {δ : Fx} (he : CEffRegR L r P δ) (φ : Fx) :
    CEffRegR (((L.and F').star F).seq φ) r ((P.and F').star F) (δ.both φ) :=
  fun π hπ γ q hq D hD hqD => by
    obtain ⟨hπδ, hπφ⟩ := Fx.has_both.1 hπ
    obtain ⟨q₁, f, ⟨hP, -⟩, -, hj⟩ := hq
    have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := (supp_left_of_join hW1 hj).trans hqD
    have h1 : EffAtR π (L.and F') D (r.den γ) q₁ :=
      (he π hπδ γ q₁ hP D hD hq₁D).conseq fun e he' => by rw [LTyR.fx_and]; exact he'
    exact ((h1.frame hW1 F hj).then_ hπφ)

end RoInv

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.proof_sr_soundInOrder (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → EqSemRuns T)
    {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hDS : DetSeq T) (hDF : DetLoop T)
    (hLaw : ∀ b, R b .law → (E b).SatOrder 𝓔 Ax b)
    (hLe : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, R b .det → (E b).DetSoundOrder) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, R b .roInv → ∀ μ, (𝒮.rel μ).toSafeRel.RoInvAtR μ)
    (h𝒮 : 𝒮.ToRuns 𝓔)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SemInOrder 𝒮 E := by
  have hG := EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔

  have gen : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg}
      {P : CAssn T Γ} {φ : Fx} (g ε : 𝓔.E Γ), (∀ π, 𝓔.pred π g → φ.has π) →
      CEffRegR L r P (φ.both (𝓔.fx ε)) → CEffRegR L r P (𝓔.fx (𝓔.seq g ε)) :=
    fun g ε hg h => h.subEff (𝓔.fx_gen g ε hg fun _ hπ => 𝓔.has_fx.2 hπ)

  have hfr : ∀ f, Sg.fresh f → (Sg.sp f).Valid True := fun f hf a b h hh g w hj => by
    obtain ⟨O, h1, h2, h3⟩ := hSg f a b h hh g w hj
    refine ⟨O, h1, h2, fun o ho => ?_⟩
    obtain ⟨B, x, h', w', e1, e2, e3, e4, e5, e6⟩ := h3 o ho
    exact ⟨B, x, h', w', e1, e2, e3, e4, e5, fun _ => e6 hf⟩

  have vR : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l}
      {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ},
      Specified.Ref.CJudg.SafeIn 𝒮 (CJudg.reg μ L r P ε : CJudg T 𝓔) → (scRuns T).ValidReg L r P := by
    intro Γ ξ l μ L r P ε h1
    have h2 := h𝒮 _ h1
    cases μ with
    | part => exact h2
    | tot => exact (Specified.Ref.scRunsSafety hE hI hW1 hL hSg).forgetReg h2
  have vL : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l}
      {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k},
      Specified.Ref.CJudg.SafeIn 𝒮 (CJudg.lab μ L t M : CJudg T 𝓔) → (scRuns T).ValidLab L t M := by
    intro Γ ξ l k μ L t M h1
    have h2 := h𝒮 _ h1
    cases μ with
    | part => exact h2
    | tot => exact (Specified.Ref.scRunsSafety hE hI hW1 hL hSg).forgetLab h2
  refine CDerOn.induction_step (motive := fun j => j.SemInOrder 𝒮 E) (fun c j hc hs => ?_) h
  replace hs := hs.mono fun _ hj => hj.2

  have hsafe : Lockset.Ref.CJudg.TySafeIn 𝒮 j := by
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
    exact CStep.safeIn 𝒮 hro hee hee' (fun _ hj => hj.proof_sr_tySafe) hs

  cases hs with
  | stoup _ => exact ⟨hsafe, CEffLabR.stoup _⟩
  | fst _ ih => exact ⟨hsafe, CEffLabR.fst ih.2⟩
  | snd _ ih => exact ⟨hsafe, CEffLabR.snd ih.2⟩
  | pair _ ih ih' => exact ⟨hsafe, CEffLabR.pair ih.2 ih'.2⟩
  | top _ => exact ⟨hsafe, CEffLabR.top⟩
  | lam _ ih => exact ⟨hsafe, CEffLabR.lam ih.2⟩
  | fix ih ih' => exact ⟨hsafe, CEffLabR.fix hE hI hW1 hL hDS hDF ih.2 ih'.2 (vL ih'.1)⟩
  | sletLab _ ih ih' => exact ⟨hsafe, CEffLabR.sletS hE hI hW1 hL hDS ih.2 ih'.2 (vL ih'.1)⟩
  | subLab _ ih hM => exact ⟨hsafe, CEffLabR.sub ih.2 hM.sound.1 hM.sound.2⟩
  | narrowLab _ ih hL' => exact ⟨hsafe, CEffLabR.narrow ih.2 (vL ih.1) hL'.sound.2⟩
  | meet _ ih ih' => exact ⟨hsafe, CEffLabR.meet ih.2 ih'.2⟩
  | frameLab _ ih F => exact ⟨hsafe, CEffLabR.frame hW1 ih.2 F⟩
  | exLab _ ih => exact ⟨hsafe, CEffLabR.ex hE hW1 ih.2⟩
  | app _ ih v hφ => exact ⟨hsafe, (CEffRegR.app ih.2 v).subEff hφ⟩
  | let_ _ ih => exact ⟨hsafe, CEffRegR.let_ (ih.2.subEff (𝓔.fx_wk _))⟩
  | letpair _ ih =>
    exact ⟨hsafe, CEffRegR.letpair (ih.2.subEff ((𝓔.fx_wk _).trans (𝓔.fx_wk _)))⟩
  | case _ ih ih' =>
    exact ⟨hsafe, (CEffRegR.case
      (ih.2.subEff ((𝓔.fx_wk _).trans (Fx.both_le_left _ _)))
      (ih'.2.subEff ((𝓔.fx_wk _).trans (Fx.both_le_right _ _)))).subEff (𝓔.fx_join _ _)⟩
  | abort _ v => exact ⟨hsafe, CEffRegR.abort v⟩
  | sletReg _ ih ih' => exact ⟨hsafe, CEffRegR.sletS hE hI hW1 hL hDS ih.2 ih'.2 (vR ih'.1)⟩
  | conseq _ ih hP => exact ⟨hsafe, ih.2.conseq hP⟩
  | narrowReg _ ih hL' => exact ⟨hsafe, ih.2.narrow (vR ih.1) hL'.sound.2⟩
  | or _ ih ih' => exact ⟨hsafe, ih.2.or ih'.2⟩
  | bot _ => exact ⟨hsafe, CEffRegR.bot⟩
  | frameReg _ ih F => exact ⟨hsafe, ih.2.frame hW1 F⟩
  | exReg _ ih => exact ⟨hsafe, CEffRegR.ex hE hW1 (ih.2.subEff (𝓔.fx_wk _))⟩
  | op _ _ v e _ hex ih =>
    exact ⟨hsafe, (CEffRegR.op hE hW1 hI hL hnb hDS _ (hSg _) v e (g := 𝓔.fx (𝓔.act _ v.lg))
      (fun π hπ γ h hh D hD hhD => hG.act _ v.lg π (𝓔.has_fx.1 hπ) _ _ h hh D
        (supports_mono hD (supports_act v.lg γ)) hhD)
      ((ih.2.conseq (Spec.lift_post_entails hex)).subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
  | opFresh _ _ v e hf _ hex ih =>
    exact ⟨hsafe, (CEffRegR.opFresh hE hW1 hI hL hnb hDS _ (hfr _ hf) v e
      (g := 𝓔.fx (𝓔.act _ v.lg))
      (fun π hπ γ h hh D hD hhD => hG.act _ v.lg π (𝓔.has_fx.1 hπ) _ _ h hh D
        (supports_mono hD (supports_act v.lg γ)) hhD)
      ((ih.2.conseq (Spec.lift_post_entails_fresh hex)).subEff (𝓔.fx_wk _))).subEff
      (𝓔.fx_seq _ _)⟩
  | observe _ e hf _ ih =>
    exact ⟨hsafe, (CEffRegR.observe hE hW1 hI hL hnb hDS e hf (g := 𝓔.fx 𝓔.observe)
      (fun π hπ γ hne h hh D hD hhD => hG.observe π (𝓔.has_fx.1 hπ) _ (hf γ hne) _ h hh D
        (supports_mono hD (supports_observe _ γ)) hhD)
      (ih.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)⟩
  | fork hΦ hent hP ih ih' =>
    exact ⟨hsafe,
      (CEffRegR.fork hE hI hW1 hL hP (ih.2.conseq (hΦ.and_ceil_entails hent))
        (SafeRel.ValidReg.conseq (vR ih.1) (hΦ.and_ceil_entails hent))
        (ih'.2.subEff (𝓔.fx_wk _))).subEff
        (𝓔.fx_gen _ _ (𝓔.pred_fork) fun π hπ =>
          Fx.has_both.2 ⟨𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).1, 𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).2⟩)⟩
  | join _ => exact ⟨hsafe, gen _ _ (fun π hπ => (𝓔.not_joinT π _ hπ).elim) CEffRegR.none⟩
  | detach _ he ih =>
    exact ⟨hsafe, gen _ _ (fun π => 𝓔.pred_detach π _) (CEffRegR.detach hE hI hW1 hL he ih.2)⟩
  | newlock _ hR _ ih =>
    exact ⟨hsafe, gen _ _ 𝓔.pred_newlock
      (CEffRegR.newlock hE hI hW1 hL hR (ih.2.subEff (𝓔.fx_wk _)))⟩
  | acquire _ _ _ =>
    exact ⟨hsafe, gen _ _ (fun π hπ => (𝓔.not_acquire π _ hπ).elim) CEffRegR.none⟩
  | acquire1 _ _ _ =>
    exact ⟨hsafe, gen _ _ (fun π hπ => (𝓔.not_acquire1 π _ hπ).elim) CEffRegR.none⟩
  | release _ _ ih =>
    exact ⟨hsafe, gen _ _ (fun π => 𝓔.pred_release π _) (CEffRegR.release hE hI hW1 hL ih.2)⟩
  | destroy _ ih =>
    exact ⟨hsafe, gen _ _ (fun π => 𝓔.pred_destroy π _) (CEffRegR.destroy hE hI hW1 hL ih.2)⟩
  | subEffectReg _ ih hle => exact ⟨hsafe, ih.2.subEff (𝓔.fx_le hle)⟩
  | thenReg _ ih δ => exact ⟨hsafe, (ih.2.then_ (𝓔.fx δ)).subEff (𝓔.fx_seq _ _)⟩
  | thenLab _ ih δ => exact ⟨hsafe, ih.2.then_ (𝓔.fx δ)⟩
  | roInv _ ih hro _ _ _ δ =>
    exact ⟨hsafe, (CEffRegR.proof_sr_roInv hW1 ih.2 (𝓔.fx δ)).subEff (𝓔.fx_seq _ _)⟩
  | fixTotal ρ hρ _ ih ih' =>
    exact ⟨hsafe, CEffLabR.fixTotal hE hI hW1 hL hDS hDF ρ hρ ih.2 ih'.2 (vL ih'.1)⟩
  | forgetLab ih => exact ⟨hsafe, ih.2⟩
  | forgetReg ih => exact ⟨hsafe, ih.2⟩
  | forkTotal hΦ hent hP _ ih ih' =>
    exact ⟨hsafe,
      (CEffRegR.forkObs hE hI hW1 hL hP (ih.2.conseq (hΦ.and_ceil_entails hent))
        (SafeRel.ValidReg.conseq (vR ih.1) (hΦ.and_ceil_entails hent))
        (ih'.2.subEff (𝓔.fx_wk _))).subEff
        (𝓔.fx_gen _ _ (𝓔.pred_fork) fun π hπ =>
          Fx.has_both.2 ⟨𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).1, 𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).2⟩)⟩
  | joinTotal _ _ =>
    exact ⟨hsafe, gen _ _ (fun π hπ => (𝓔.not_joinT π _ hπ).elim) CEffRegR.none⟩

  | eqEffectReg _ _ ihe ih' =>
    exact ⟨hsafe, CEffRegR.of_le hW1
      (fun γ q hq D hD hqD => hLe (.inl hc) (ihe γ q hq D hD hqD)) ih'.2⟩
  | eqEffectLab _ _ _ ihe ih' =>
    exact ⟨hsafe, CEffLabR.of_le hW1
      (fun γ e q hq D hD hqD => hLe (.inr hc) (ihe γ e q hq D hD hqD)) ih'.2⟩
  | reflReg ih =>
    exact CEqRegRuns.refl hW1 (h𝒮 _ ih.1)
  | symmReg ih =>
    exact CEqRegRuns.symm ih
  | transReg ih ih' =>
    exact CEqRegRuns.trans ih ih'
  | eqConseq ih hP =>
    exact CEqRegRuns.conseq ih hP
  | eqNarrowReg ih hL =>
    exact CEqRegRuns.narrow ih hL.sound.1
  | eqOr ih ih' =>
    exact CEqRegRuns.or ih ih'
  | eqEx ih =>
    exact CEqRegRuns.ex ih
  | eqBot =>
    exact CEqRegRuns.bot
  | eqFrameReg ih F =>
    exact CEqRegRuns.frame hW1 ih F
  | effReg ih hL =>
    exact CEqRegRuns.narrow ih fun γ e => (LTyR.at_eq_of_set_eq hL γ e).subset
  | reflLab ih =>
    exact CEqLabRuns.refl hW1 (h𝒮 _ ih.1)
  | symmLab ih =>
    exact CEqLabRuns.symm ih
  | transLab ih ih' =>
    exact CEqLabRuns.trans ih ih'
  | eqSubLab ih hM =>
    exact CEqLabRuns.sub ih hM.sound.1
  | eqNarrowLab ih hL =>
    exact CEqLabRuns.narrow ih hL.sound.1
  | eqFrameLab ih F =>
    exact CEqLabRuns.frame hW1 ih F
  | effLab ih hL hM =>
    exact CEqLabRuns.sub (CEqLabRuns.narrow ih fun γ e => (LTyR.at_eq_of_set_eq hL γ e).subset)
      fun γ e => (LTyR.at_eq_of_set_eq hM γ e).superset
  | eqMeet ih ih' =>
    exact CEqLabRuns.meet ih ih'
  | eqExLab ih =>
    exact CEqLabRuns.exLab ih
  | congFst ih =>
    exact CEqLabRuns.fst ih
  | congSnd ih =>
    exact CEqLabRuns.snd ih
  | congPair ih ih' =>
    exact CEqLabRuns.pair ih ih'
  | congLam φ ih =>
    exact CEqLabRuns.lam φ ih
  | congFix ih ih' =>
    exact CEqLabRuns.fix ih ih'
  | congSletLab ih ih' =>
    exact CEqLabRuns.slet ih ih'
  | congApp ih v =>
    exact CEqRegRuns.app ih v
  | congLet ih =>
    exact CEqRegRuns.let_ ih
  | congLetpair ih =>
    exact CEqRegRuns.letpair ih
  | congOp _ v e _ hex ih =>
    exact CEqRegRuns.op hE hW1 hI hL _ (hSg _) v e (ih.conseq (Spec.lift_post_entails hex))
  | congOpFresh _ v e hf _ hex ih =>
    exact CEqRegRuns.opFresh hE hW1 hI hL _ (hfr _ hf) v e
      (ih.conseq (Spec.lift_post_entails_fresh hex))
  | congCase ih ih' =>
    exact CEqRegRuns.case ih ih'
  | congSletReg ih ih' =>
    exact CEqRegRuns.slet ih ih'
  | andBeta1 ih _ =>
    exact CEqLabRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ => CTm.den_fst_pair _ _ γ
  | andBeta2 ih _ =>
    exact CEqLabRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ => CTm.den_snd_pair _ _ γ
  | andEta ih _ =>
    exact CEqLabRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ => CTm.den_pair_eta _ γ
  | topEta ih _ =>
    exact CEqLabRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ => CTm.den_top_eta _ .top γ
  | arrEta ih _ =>
    exact CEqLabRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ => CTm.den_lam_eta _ γ
  | stoupBetaLab ih _ =>
    exact CEqLabRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ => CTm.den_slet_beta _ _ γ
  | @arrBeta _ _ _ _ _ _ _ _ _ r v ih _ =>
    exact CEqRegRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ _ => CTm.den_app_lam r v γ
  | @letBeta _ _ _ _ _ _ _ _ _ r v ih _ =>
    exact CEqRegRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ _ => CTm.den_let_beta r v γ
  | @prodBeta _ _ _ _ _ _ _ _ _ _ r v w ih _ =>
    exact CEqRegRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ _ => CTm.den_pair_beta r v w γ
  | @prodEta _ _ _ _ _ _ _ _ _ _ r v ih _ =>
    exact CEqRegRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ _ => CTm.den_letpair_eta r v γ
  | @sumBetaL _ _ _ _ _ _ _ _ _ _ v r₁ r₂ ih _ =>
    exact CEqRegRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ _ => CTm.den_case_inl v r₁ r₂ γ
  | @sumBetaR _ _ _ _ _ _ _ _ _ _ v r₁ r₂ ih _ =>
    exact CEqRegRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ _ => CTm.den_case_inr v r₁ r₂ γ
  | @sumEta _ _ _ _ _ _ _ _ _ _ v r ih _ =>
    exact CEqRegRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ _ => CTm.den_case_eta v r γ
  | @stoupBetaReg _ _ _ _ _ _ _ _ _ t r ih _ =>
    exact CEqRegRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ _ => CTm.den_slet_beta t r γ
  | @zeroEta _ _ _ _ _ _ _ _ r r' u ih _ =>
    exact CEqRegRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ _ => CTm.den_zero_eta u r r' γ
  | rewrite r hvw ih _ =>
    exact CEqRegRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ hne => CTm.den_rewrite r (hvw γ hne)
  | fixBeta ih _ =>
    exact CEqLabRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ => CTm.den_fix_beta _ _ γ
  | fixNat ih _ =>
    exact CEqLabRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ => CTm.den_fix_nat _ _ _ γ
  | fixDiag ih _ =>
    exact CEqLabRuns.of_eq hW1 (h𝒮 _ ih.1) fun γ => CTm.den_fix_diag _ _ γ
  | fixUnique ρ hρ hwf ihs iht ih =>
    exact CEqLabRuns.fixUnique hW1 ρ hρ hwf (h𝒮 _ ihs.1) (h𝒮 _ iht.1) ih
  | fixUnif hp ihs iht iht' ihh ih =>
    exact CEqLabRuns.fixUnif hW1 (hU _ hc) hp (h𝒮 _ ihs.1) (h𝒮 _ iht.1) (h𝒮 _ iht'.1) (h𝒮 _ ihh.1)
      ih
  | fixUnifN hp hk ihs iht iht' ihh ih =>
    exact CEqLabRuns.fixUnifN hW1 (hUN _ hc) hp hk (h𝒮 _ ihs.1) (h𝒮 _ iht.1) (h𝒮 _ iht'.1)
      (h𝒮 _ ihh.1) ih

  | det ih hnb₁ ih' hdet hnb₂ ihe =>
    exact hDet _ hc (h𝒮 _ ih.1) ih.2 (𝓔.has_fx.2 hnb₁) (h𝒮 _ ih'.1) ih'.2 (𝓔.has_fx.2 hdet)
      (𝓔.has_fx.2 hnb₂) ihe
  | congObserve e hfun hobs ih =>
    exact CEqRegRuns.observe hE hW1 hI hL e hfun hobs ih
  | ghostAssnObserve r hPP' ih =>
    obtain rfl := Assn.ext hPP'
    exact CEqRegRuns.refl hW1 (h𝒮 _ ih.1)
  | congFork hΦ hent hP ih ih' =>
    exact CEqRegRuns.fork hE hW1 hI hL hP (ih.conseq (hΦ.and_ceil_entails hent)) ih'
  | congJoin ih =>
    exact CEqRegRuns.join hE hW1 hI hL ih
  | congDetach he ih =>
    exact CEqRegRuns.detach hE hW1 hI hL he ih
  | congNewlock hR ih =>
    exact CEqRegRuns.newlock hE hW1 hI hL hR ih
  | congAcquire ih =>
    exact CEqRegRuns.acquire hE hW1 hI hL ih
  | congRelease ih =>
    exact CEqRegRuns.release hE hW1 hI hL ih
  | congDestroy ih =>
    exact CEqRegRuns.destroy hE hW1 hI hL ih

  | law hl ihT ih ih' =>
    exact hLaw _ hc (hl.mono fun j hj => (ihT j hj).proof_sr_validOrder h𝒮) (h𝒮 _ ih.1) (h𝒮 _ ih'.1)

theorem CDerOn.proof_sr_soundOrder (E : Bool → EqSemRuns T) {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hDS : DetSeq T) (hDF : DetLoop T)
    (hLaw : ∀ b, R b .law → (E b).SatOrder 𝓔 Ax b)
    (hLe : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, R b .det → (E b).DetSoundOrder) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRoT : ∀ b, R b .roInv → (scTot T).RoInvAtR .tot)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SemOrder E :=
  (CJudg.proof_sr_semInOrder_scRuns hE hI hW1 hL hSg).1
    (CDerOn.proof_sr_soundInOrder (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) E hE hI hW1 hL hSg h𝓔 hnb
    hDS hDF hLaw
      hLe hDet hU hUN
      (fun b hb μ => by
        cases μ with
        | part => exact scRuns_roInvAtR hW1
        | tot => exact hRoT b hb)
      (Specified.Ref.scRunsSafety_toRuns hE hI hW1 hL hSg) h)

section Pool

variable {R : Bool → CRuleD16 → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hDS : DetSeq T) (hDF : DetLoop T)
  (hLaw : ∀ b, R b .law → (EqSemRuns.pool T hE hI hW1 hL).SatOrder 𝓔 Ax b)
  (hDet : ∀ b, R b .det → (EqSemRuns.pool T hE hI hW1 hL).DetSoundOrder)
  (hU : ∀ b, R b .fixUnif → (EqSemRuns.pool T hE hI hW1 hL).Unif)
  (hRoT : ∀ b, R b .roInv → (scTot T).RoInvAtR .tot)

include hSg h𝓔 hnb hDS hDF hLaw hDet hU hRoT

theorem CDerOn.proof_sr_sem_pool_order {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemOrder (fun _ => EqSemRuns.pool T hE hI hW1 hL) :=
  CDerOn.proof_sr_soundOrder (fun _ => EqSemRuns.pool T hE hI hW1 hL) hE hI hW1 hL hSg h𝓔 hnb hDS hDF hLaw
    (fun _ => _root_.SSA.SC.EqSemRuns.pool_inOrder hE hI hW1 hL) hDet hU
    (fun _ _ => EqSemRuns.pool_unifN T hE hI hW1 hL) hRoT h

theorem CDerOn.proof_sr_eqReg_pool_order {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {b : Bool}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P ∧
      ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
        _root_.SSA.Pool.EquivRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1 :=
  have he : CEqRegRuns (EqSemRuns.pool T hE hI hW1 hL) L r r' P :=
    CDerOn.proof_sr_sem_pool_order hE hI hW1 hL hSg h𝓔 hnb hDS hDF hLaw hDet hU hRoT h
  ⟨he.left, he.right, fun γ q hq D hD hqD => (he γ q hq D hD hqD).2.2⟩

end Pool

end Ref

end SSA.RunOrder
