module

public import Silmaril.SSA.RunEffectRules.Derivation.Defs
public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolUnifEqRuns.Thms
public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqCongRuns.Thms
public import Silmaril.SSA.RunEffectRules.Choice.Thms
public import Silmaril.SSA.RunCong.ThreadLaws.Thms
public import Silmaril.SSA.RunEffects.Structural.Thms

/-! The equality cases of Neel Krishnaswami's SC/Conc/Sound, specialized
to his equality on valid runs, with §7 run effects in the premises. -/

public section

namespace SSA.RunEffects.Judgment.Proofs

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {c : SSA.Ref.CRuleD16} {a : CJudg T 𝓔}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
  (spec : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
include he hi hw hl h0 spec

theorem equation_step (h : RunOrder.Ref.CStep Sg.lift 𝓔 Ax Meaning c a)
    (check : Guard c a) (eq : ¬ a.IsTy) : Meaning a := by
  let E := SSA.SC.EqSemRuns.pool T he hi hw hl
  have fresh : ∀ f, Sg.fresh f → (Sg.sp f).Valid True := fun f hf a b h hh g w hj => by
    obtain ⟨O, h1, h2, h3⟩ := spec f a b h hh g w hj
    refine ⟨O,h1,h2,fun o ho => ?_⟩
    obtain ⟨B,x,h',w',e1,e2,e3,e4,e5,e6⟩ := h3 o ho
    exact ⟨B,x,h',w',e1,e2,e3,e4,e5,fun _ => e6 hf⟩
  cases h with
  | reflReg ih =>
    exact CEqRegRuns.refl (E := E) hw ih.1
  | symmReg ih =>
    exact CEqRegRuns.symm (E := E) ih
  | transReg ih ih' =>
    exact CEqRegRuns.trans (E := E) ih ih'
  | eqConseq ih hP =>
    exact CEqRegRuns.conseq (E := E) ih hP
  | eqNarrowReg ih hL =>
    exact CEqRegRuns.narrow (E := E) ih hL.sound.1
  | eqOr ih ih' =>
    exact CEqRegRuns.or (E := E) ih ih'
  | eqEx ih =>
    exact CEqRegRuns.ex (E := E) ih
  | eqBot =>
    exact CEqRegRuns.bot (E := E)
  | eqFrameReg ih F =>
    exact CEqRegRuns.frame (E := E) hw ih F
  | effReg ih hL =>
    exact CEqRegRuns.narrow (E := E) ih fun γ e => (LTyR.at_eq_of_set_eq hL γ e).subset
  | reflLab ih =>
    exact CEqLabRuns.refl (E := E) hw ih.1
  | symmLab ih =>
    exact CEqLabRuns.symm (E := E) ih
  | transLab ih ih' =>
    exact CEqLabRuns.trans (E := E) ih ih'
  | eqSubLab ih hM =>
    exact CEqLabRuns.sub (E := E) ih hM.sound.1
  | eqNarrowLab ih hL =>
    exact CEqLabRuns.narrow (E := E) ih hL.sound.1
  | eqFrameLab ih F =>
    exact CEqLabRuns.frame (E := E) hw ih F
  | effLab ih hL hM =>
    exact CEqLabRuns.sub (E := E) (CEqLabRuns.narrow (E := E) ih fun γ e => (LTyR.at_eq_of_set_eq hL γ e).subset)
      fun γ e => (LTyR.at_eq_of_set_eq hM γ e).superset
  | eqMeet h h' => exact CEqLabRuns.meet (E := E) h h'
  | eqExLab h => exact CEqLabRuns.exLab (E := E) h
  | congFst ih =>
    exact CEqLabRuns.fst (E := E) ih
  | congSnd ih =>
    exact CEqLabRuns.snd (E := E) ih
  | congPair ih ih' =>
    exact CEqLabRuns.pair (E := E) ih ih'
  | congLam φ ih =>
    exact CEqLabRuns.lam (E := E) φ ih
  | congFix ih ih' =>
    exact CEqLabRuns.fix (E := E) ih ih'
  | congSletLab ih ih' =>
    exact CEqLabRuns.slet (E := E) ih ih'
  | congApp ih v =>
    exact CEqRegRuns.app (E := E) ih v
  | congLet ih =>
    exact CEqRegRuns.let_ (E := E) ih
  | congLetpair ih =>
    exact CEqRegRuns.letpair (E := E) ih
  | congCase ih ih' =>
    exact CEqRegRuns.case (E := E) ih ih'
  | congSletReg ih ih' =>
    exact CEqRegRuns.slet (E := E) ih ih'
  | andBeta1 ih _ =>
    exact CEqLabRuns.of_eq (E := E) hw ih.1 fun γ => CTm.den_fst_pair _ _ γ
  | andBeta2 ih _ =>
    exact CEqLabRuns.of_eq (E := E) hw ih.1 fun γ => CTm.den_snd_pair _ _ γ
  | andEta ih _ =>
    exact CEqLabRuns.of_eq (E := E) hw ih.1 fun γ => CTm.den_pair_eta _ γ
  | topEta ih _ =>
    exact CEqLabRuns.of_eq (E := E) hw ih.1 fun γ => CTm.den_top_eta _ .top γ
  | arrEta ih _ =>
    exact CEqLabRuns.of_eq (E := E) hw ih.1 fun γ => CTm.den_lam_eta _ γ
  | stoupBetaLab ih _ =>
    exact CEqLabRuns.of_eq (E := E) hw ih.1 fun γ => CTm.den_slet_beta _ _ γ
  | @arrBeta _ _ _ _ _ _ _ _ _ r v ih _ =>
    exact CEqRegRuns.of_eq (E := E) hw ih.1 fun γ _ => CTm.den_app_lam r v γ
  | @letBeta _ _ _ _ _ _ _ _ _ r v ih _ =>
    exact CEqRegRuns.of_eq (E := E) hw ih.1 fun γ _ => CTm.den_let_beta r v γ
  | @prodBeta _ _ _ _ _ _ _ _ _ _ r v w ih _ =>
    exact CEqRegRuns.of_eq (E := E) hw ih.1 fun γ _ => CTm.den_pair_beta r v w γ
  | @prodEta _ _ _ _ _ _ _ _ _ _ r v ih _ =>
    exact CEqRegRuns.of_eq (E := E) hw ih.1 fun γ _ => CTm.den_letpair_eta r v γ
  | @sumBetaL _ _ _ _ _ _ _ _ _ _ v r₁ r₂ ih _ =>
    exact CEqRegRuns.of_eq (E := E) hw ih.1 fun γ _ => CTm.den_case_inl v r₁ r₂ γ
  | @sumBetaR _ _ _ _ _ _ _ _ _ _ v r₁ r₂ ih _ =>
    exact CEqRegRuns.of_eq (E := E) hw ih.1 fun γ _ => CTm.den_case_inr v r₁ r₂ γ
  | @sumEta _ _ _ _ _ _ _ _ _ _ v r ih _ =>
    exact CEqRegRuns.of_eq (E := E) hw ih.1 fun γ _ => CTm.den_case_eta v r γ
  | @stoupBetaReg _ _ _ _ _ _ _ _ _ t r ih _ =>
    exact CEqRegRuns.of_eq (E := E) hw ih.1 fun γ _ => CTm.den_slet_beta t r γ
  | @zeroEta _ _ _ _ _ _ _ _ r r' u ih _ =>
    exact CEqRegRuns.of_eq (E := E) hw ih.1 fun γ _ => CTm.den_zero_eta u r r' γ
  | rewrite r hvw ih _ =>
    exact CEqRegRuns.of_eq (E := E) hw ih.1 fun γ hne => CTm.den_rewrite r (hvw γ hne)
  | fixBeta ih _ =>
    exact CEqLabRuns.of_eq (E := E) hw ih.1 fun γ => CTm.den_fix_beta _ _ γ
  | fixNat ih _ =>
    exact CEqLabRuns.of_eq (E := E) hw ih.1 fun γ => CTm.den_fix_nat _ _ _ γ
  | fixDiag ih _ =>
    exact CEqLabRuns.of_eq (E := E) hw ih.1 fun γ => CTm.den_fix_diag _ _ γ
  | fixUnique ρ hρ hwf ihs iht ih =>
    exact CEqLabRuns.fixUnique (E := E) hw ρ hρ hwf ihs.1 iht.1 ih
  | fixUnif pure hs ht ht' hh eqn =>
    exact CEqLabRuns.fixUnif hw (check he hi hw hl) pure hs.1 ht.1 ht'.1 hh.1 eqn
  | fixUnifN pure keeps hs ht ht' hh eqn =>
    exact CEqLabRuns.fixUnif_pool he hw hi hl pure keeps hs.1 ht.1 ht'.1 hh.1 eqn
  | ghostAssnObserve r hPP' ih =>
    obtain rfl := Assn.ext hPP'
    exact CEqRegRuns.refl (E := E) hw ih.1

  | congOp _ v e _ exch hr =>
    exact CEqRegRuns.op (E := E) he hw hi hl _ (spec _) v e
      (CEqRegRuns.conseq (E := E) hr (Spec.lift_post_entails exch))
  | congOpFresh _ v e hf _ exch hr =>
    exact CEqRegRuns.opFresh (E := E) he hw hi hl _ (fresh _ hf) v e
      (CEqRegRuns.conseq (E := E) hr (Spec.lift_post_entails_fresh exch))
  | congObserve e hf ho hr => exact CEqRegRuns.observe (E := E) he hw hi hl e hf ho hr
  | congFork pure ent prec child parent =>
    exact CEqRegRuns.fork (E := E) he hw hi hl prec
      (CEqRegRuns.conseq (E := E) child (pure.and_ceil_entails ent)) parent
  | congJoin hr => exact CEqRegRuns.join (E := E) he hw hi hl hr
  | congDetach empty hr => exact CEqRegRuns.detach (E := E) he hw hi hl empty hr
  | congNewlock prec hr => exact CEqRegRuns.newlock (E := E) he hw hi hl prec hr
  | congAcquire hr => exact CEqRegRuns.acquire (E := E) he hw hi hl hr
  | congRelease hr => exact CEqRegRuns.release (E := E) he hw hi hl hr
  | congDestroy hr => exact CEqRegRuns.destroy (E := E) he hw hi hl hr
  | det _ _ hr det nb absorption =>
    exact choice_det he hi hw hl h0 absorption hr (𝓔.has_fx.mpr det)
      (check.imp_right (progress_iff hr.2 (𝓔.has_fx.mpr nb)).mpr)
  | law _ _ hr hs =>
    rcases check with agree | tree
    · exact agree.ceqReg he hi hw h0 hr.1 hs.1
    · exact (ceqReg_pool_runs_iff hw).mpr ⟨hr.1,hs.1,poolEqAt_of_runs hr.1 hs.1 tree⟩
  | _ => exact (eq trivial).elim

end SSA.RunEffects.Judgment.Proofs
