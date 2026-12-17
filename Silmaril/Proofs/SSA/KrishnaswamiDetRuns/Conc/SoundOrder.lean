module

public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.SoundOrder.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundOrder.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V4b3f8f5b.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.proof_effR {R : Bool → _root_.SSA.Ref.CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hRo : ∀ b, ¬ R b .roInv)
    (hEqR : R false .eqEffectReg → ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
      {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ},
      RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P) →
      ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
        _root_.SSA.Pool.LeRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1)
    (hEqL : R false .eqEffectLab → ∀ {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
      {L : LTyR T.parts Γ l} {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k},
      RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R (.eqLab false L t t' M) →
      ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
        supp q.1 ⊆ D → _root_.SSA.Pool.LeRet I.Mt T.sem D (t.den γ e) (t'.den γ e) q.1)
    {j : CJudg T 𝓔} (h : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R j) :
    Lockset.Ref.CJudg.TySafeIn (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) j ∧ CJudg.EffR j := by
  have hG := EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔
  have gen : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg}
      {P : CAssn T Γ} {φ : Fx} (g ε : 𝓔.E Γ), (∀ π, 𝓔.pred π g → φ.has π) →
      SC.CEffRegR L r P (φ.both (𝓔.fx ε)) → SC.CEffRegR L r P (𝓔.fx (𝓔.seq g ε)) :=
    fun g ε hg h => h.subEff (𝓔.fx_gen g ε hg fun _ hπ => 𝓔.has_fx.2 hπ)
  have hfr : ∀ f, Sg.fresh f → (Sg.sp f).Valid True := fun f hf a b h hh g w hj => by
    obtain ⟨O, h1, h2, h3⟩ := hSg f a b h hh g w hj
    refine ⟨O, h1, h2, fun o ho => ?_⟩
    obtain ⟨B, x, h', w', e1, e2, e3, e4, e5, e6⟩ := h3 o ho
    exact ⟨B, x, h', w', e1, e2, e3, e4, e5, fun _ => e6 hf⟩
  have vR : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l}
      {r : CTm T Γ ξ l .reg} {P : CAssn T Γ},
      ((Specified.Ref.scRunsSafety hE hI hW1 hL hSg).rel μ).ValidReg L r P → (scRuns T).ValidReg L r P := by
    intro Γ ξ l μ L r P h1
    cases μ with
    | part => exact h1
    | tot => exact (Specified.Ref.scRunsSafety hE hI hW1 hL hSg).forgetReg h1
  have vL : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l}
      {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k},
      ((Specified.Ref.scRunsSafety hE hI hW1 hL hSg).rel μ).ValidLab L t M → (scRuns T).ValidLab L t M := by
    intro Γ ξ l k μ L t M h1
    cases μ with
    | part => exact h1
    | tot => exact (Specified.Ref.scRunsSafety hE hI hW1 hL hSg).forgetLab h1
  refine RunOrder.Ref.CDerOn.induction_step
    (motive := fun j => Lockset.Ref.CJudg.TySafeIn (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) j ∧ CJudg.EffR j)
    (fun c j hc hs => ?_) h
  have hsafe : Lockset.Ref.CJudg.TySafeIn (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) j := by
    have hs' := hs.mono fun _ hj => hj.2
    have hro : c ≠ .roInv := fun e => hRo _ (e ▸ hc)
    by_cases hee : c = .eqEffectReg
    · subst hee
      cases hs' with
      | eqEffectReg _ ih _ _ => exact ih.1
    by_cases hee' : c = .eqEffectLab
    · subst hee'
      cases hs' with
      | eqEffectLab _ ih hM _ _ =>
        exact SafeRel.ValidLab.sub ih.1 fun γ e => (LTyR.at_eq_of_set_eq hM γ e).superset
    exact RunOrder.Ref.CStep.safeIn (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) hro hee hee' (fun _ hj => hj.1) hs'
  refine ⟨hsafe, ?_⟩
  cases hs with
  | stoup _ => exact SC.CEffLabR.stoup _
  | fst _ ih => exact SC.CEffLabR.fst ih.2.2
  | snd _ ih => exact SC.CEffLabR.snd ih.2.2
  | pair _ ih ih' => exact SC.CEffLabR.pair ih.2.2 ih'.2.2
  | top _ => exact SC.CEffLabR.top
  | lam _ ih => exact SC.CEffLabR.lam ih.2.2
  | fix ih ih' => exact SC.CEffLabR.fix hE hI hW1 hL ih.2.2 ih'.2.2 (vL ih'.2.1)
  | sletLab _ ih ih' => exact SC.CEffLabR.sletS hE hI hW1 hL ih.2.2 ih'.2.2 (vL ih'.2.1)
  | subLab _ ih hM => exact SC.CEffLabR.sub ih.2.2 hM.sound.1 hM.sound.2
  | narrowLab _ ih hL' => exact SC.CEffLabR.narrow ih.2.2 (vL ih.2.1) hL'.sound.2
  | meet _ ih ih' => exact SC.CEffLabR.meet ih.2.2 ih'.2.2
  | frameLab _ ih F => exact SC.CEffLabR.frame hW1 ih.2.2 F
  | exLab _ ih => exact SC.CEffLabR.ex hE hW1 ih.2.2
  | app _ ih v hφ => exact (SC.CEffRegR.app ih.2.2 v).subEff hφ
  | let_ _ ih => exact SC.CEffRegR.let_ (ih.2.2.subEff (𝓔.fx_wk _))
  | letpair _ ih => exact SC.CEffRegR.letpair (ih.2.2.subEff ((𝓔.fx_wk _).trans (𝓔.fx_wk _)))
  | case _ ih ih' =>
    exact (SC.CEffRegR.case
      (ih.2.2.subEff ((𝓔.fx_wk _).trans (Fx.both_le_left _ _)))
      (ih'.2.2.subEff ((𝓔.fx_wk _).trans (Fx.both_le_right _ _)))).subEff (𝓔.fx_join _ _)
  | abort _ v => exact SC.CEffRegR.abort v
  | sletReg _ ih ih' => exact SC.CEffRegR.sletS hE hI hW1 hL ih.2.2 ih'.2.2 (vR ih'.2.1)
  | conseq _ ih hP => exact ih.2.2.conseq hP
  | narrowReg _ ih hL' => exact ih.2.2.narrow (vR ih.2.1) hL'.sound.2
  | or _ ih ih' => exact ih.2.2.or ih'.2.2
  | bot _ => exact SC.CEffRegR.bot
  | frameReg _ ih F => exact ih.2.2.frame hW1 F
  | exReg _ ih => exact SC.CEffRegR.ex hE hW1 (ih.2.2.subEff (𝓔.fx_wk _))
  | op _ _ v e _ hex ih =>
    exact (SC.CEffRegR.op hE hW1 hI hL hnb _ (hSg _) v e (g := 𝓔.fx (𝓔.act _ v.lg))
      (fun π hπ γ h hh D hD hhD => hG.act _ v.lg π (𝓔.has_fx.1 hπ) _ _ h hh D
        (supports_mono hD (supports_act v.lg γ)) hhD)
      ((ih.2.2.conseq (Spec.lift_post_entails hex)).subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)
  | opFresh _ _ v e hf _ hex ih =>
    exact (SC.CEffRegR.opFresh hE hW1 hI hL hnb _ (hfr _ hf) v e (g := 𝓔.fx (𝓔.act _ v.lg))
      (fun π hπ γ h hh D hD hhD => hG.act _ v.lg π (𝓔.has_fx.1 hπ) _ _ h hh D
        (supports_mono hD (supports_act v.lg γ)) hhD)
      ((ih.2.2.conseq (Spec.lift_post_entails_fresh hex)).subEff (𝓔.fx_wk _))).subEff
      (𝓔.fx_seq _ _)
  | observe _ e hf _ ih =>
    exact (SC.CEffRegR.observe hE hW1 hI hL hnb e hf (g := 𝓔.fx 𝓔.observe)
      (fun π hπ γ hne h hh D hD hhD => hG.observe π (𝓔.has_fx.1 hπ) _ (hf γ hne) _ h hh D
        (supports_mono hD (supports_observe _ γ)) hhD)
      (ih.2.2.subEff (𝓔.fx_wk _))).subEff (𝓔.fx_seq _ _)
  | fork hΦ hent hP ih ih' =>
    exact (SC.CEffRegR.fork hE hI hW1 hL hP (ih.2.2.conseq (hΦ.and_ceil_entails hent))
        (SafeRel.ValidReg.conseq (vR ih.2.1) (hΦ.and_ceil_entails hent))
        (ih'.2.2.subEff (𝓔.fx_wk _))).subEff
        (𝓔.fx_gen _ _ (𝓔.pred_fork) fun π hπ =>
          Fx.has_both.2 ⟨𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).1, 𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).2⟩)
  | join _ => exact gen _ _ (fun π hπ => (𝓔.not_joinT π _ hπ).elim) SC.CEffRegR.none
  | detach _ he ih =>
    exact gen _ _ (fun π => 𝓔.pred_detach π _) (SC.CEffRegR.detach hE hI hW1 hL he ih.2.2)
  | newlock _ hR _ ih =>
    exact gen _ _ 𝓔.pred_newlock
      (SC.CEffRegR.newlock hE hI hW1 hL hR (ih.2.2.subEff (𝓔.fx_wk _)))
  | acquire _ _ _ => exact gen _ _ (fun π hπ => (𝓔.not_acquire π _ hπ).elim) SC.CEffRegR.none
  | acquire1 _ _ _ => exact gen _ _ (fun π hπ => (𝓔.not_acquire1 π _ hπ).elim) SC.CEffRegR.none
  | release _ _ ih =>
    exact gen _ _ (fun π => 𝓔.pred_release π _) (SC.CEffRegR.release hE hI hW1 hL ih.2.2)
  | destroy _ ih =>
    exact gen _ _ (fun π => 𝓔.pred_destroy π _) (SC.CEffRegR.destroy hE hI hW1 hL ih.2.2)
  | subEffectReg _ ih hle => exact ih.2.2.subEff (𝓔.fx_le hle)
  | thenReg _ ih δ => exact (ih.2.2.then_ (𝓔.fx δ)).subEff (𝓔.fx_seq _ _)
  | thenLab _ ih δ => exact ih.2.2.then_ (𝓔.fx δ)
  | roInv _ ih hro _ _ _ δ => exact (hRo _ hc).elim
  | fixTotal ρ hρ _ ih ih' =>
    exact SC.CEffLabR.fixTotal hE hI hW1 hL ρ hρ ih.2.2 ih'.2.2 (vL ih'.2.1)
  | forgetLab ih => exact ih.2.2
  | forgetReg ih => exact ih.2.2
  | forkTotal hΦ hent hP _ ih ih' =>
    exact (SC.CEffRegR.forkObs hE hI hW1 hL hP (ih.2.2.conseq (hΦ.and_ceil_entails hent))
        (SafeRel.ValidReg.conseq (vR ih.2.1) (hΦ.and_ceil_entails hent))
        (ih'.2.2.subEff (𝓔.fx_wk _))).subEff
        (𝓔.fx_gen _ _ (𝓔.pred_fork) fun π hπ =>
          Fx.has_both.2 ⟨𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).1, 𝓔.has_fx.2 (𝓔.pred_par _ _ _ hπ).2⟩)
  | joinTotal _ _ => exact gen _ _ (fun π hπ => (𝓔.not_joinT π _ hπ).elim) SC.CEffRegR.none
  | eqEffectReg _ _ ihe ih' => exact SC.CEffRegR.of_le hW1 (hEqR hc ihe.1) ih'.2.2
  | eqEffectLab _ _ _ ihe ih' => exact SC.CEffLabR.of_le hW1 (hEqL hc ihe.1) ih'.2.2
  | _ => exact trivial

section Corollaries

variable {R : Bool → _root_.SSA.Ref.CRuleD16 → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hRo : ∀ b, ¬ R b .roInv) (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)

include hE hI hW1 hL hSg h𝓔 hnb hRo hR hR'

theorem CDerOn.proof_reg_effR {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) : SC.CEffRegR L r P (𝓔.fx ε) :=
  (CDerOn.proof_effR hE hI hW1 hL hSg h𝓔 hnb hRo (fun h => (hR h).elim)
    (fun h => (hR' h).elim) h).2

theorem CDerOn.proof_lab_effR {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R (.lab μ L t M)) : SC.CEffLabR L t M :=
  (CDerOn.proof_effR hE hI hW1 hL hSg h𝓔 hnb hRo (fun h => (hR h).elim)
    (fun h => (hR' h).elim) h).2

end Corollaries

end SSA.V4b3f8f5b.Ref
