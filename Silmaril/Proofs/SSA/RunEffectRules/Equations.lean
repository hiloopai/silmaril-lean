module

public import Silmaril.SSA.RunEffectRules.Derivation.Defs
public import Silmaril.SSA.RunCong.EqSemRunsRules.Thms
public import Silmaril.SSA.KrishnaswamiLoopRuns.Conc.EqPoolRuns.Thms
public import Silmaril.SSA.RunCong.Choice.Thms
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
include he hi hw hl h0

theorem equation_step (h : CStep Sg 𝓔 Ax Meaning c a)
    (check : Guard c a) (eq : ¬ a.IsTy) : Meaning a := by
  let E := SSA.SC.EqSemRuns.pool T he hi hw hl
  cases h with
  | reflReg ih =>
    exact SSA.SC.CEqRegRuns.refl (E := E) hw ih.1
  | symmReg ih =>
    exact SSA.SC.CEqRegRuns.symm (E := E) ih
  | transReg ih ih' =>
    exact SSA.SC.CEqRegRuns.trans (E := E) ih ih'
  | eqConseq ih hP =>
    exact SSA.SC.CEqRegRuns.conseq (E := E) ih hP
  | eqNarrowReg ih hL =>
    exact SSA.SC.CEqRegRuns.narrow (E := E) ih hL.sound.1
  | eqOr ih ih' =>
    exact SSA.SC.CEqRegRuns.or (E := E) ih ih'
  | eqEx ih =>
    exact SSA.SC.CEqRegRuns.ex (E := E) ih
  | eqBot =>
    exact SSA.SC.CEqRegRuns.bot (E := E)
  | eqFrameReg ih F =>
    exact SSA.SC.CEqRegRuns.frame (E := E) hw ih F
  | effReg ih hL =>
    exact SSA.SC.CEqRegRuns.narrow (E := E) ih fun γ e => (LTyR.at_eq_of_set_eq hL γ e).subset
  | reflLab ih =>
    exact SSA.SC.CEqLabRuns.refl (E := E) hw ih.1
  | symmLab ih =>
    exact SSA.SC.CEqLabRuns.symm (E := E) ih
  | transLab ih ih' =>
    exact SSA.SC.CEqLabRuns.trans (E := E) ih ih'
  | eqSubLab ih hM =>
    exact SSA.SC.CEqLabRuns.sub (E := E) ih hM.sound.1
  | eqNarrowLab ih hL =>
    exact SSA.SC.CEqLabRuns.narrow (E := E) ih hL.sound.1
  | eqFrameLab ih F =>
    exact SSA.SC.CEqLabRuns.frame (E := E) hw ih F
  | effLab ih hL hM =>
    exact SSA.SC.CEqLabRuns.sub (E := E) (SSA.SC.CEqLabRuns.narrow (E := E) ih fun γ e => (LTyR.at_eq_of_set_eq hL γ e).subset)
      fun γ e => (LTyR.at_eq_of_set_eq hM γ e).superset
  | congFst ih =>
    exact SSA.SC.CEqLabRuns.fst (E := E) ih
  | congSnd ih =>
    exact SSA.SC.CEqLabRuns.snd (E := E) ih
  | congPair ih ih' =>
    exact SSA.SC.CEqLabRuns.pair (E := E) ih ih'
  | congLam φ ih =>
    exact SSA.SC.CEqLabRuns.lam (E := E) φ ih
  | congFix ih ih' =>
    exact SSA.SC.CEqLabRuns.fix (E := E) ih ih'
  | congSletLab ih ih' =>
    exact SSA.SC.CEqLabRuns.slet (E := E) ih ih'
  | congApp ih v =>
    exact SSA.SC.CEqRegRuns.app (E := E) ih v
  | congLet ih =>
    exact SSA.SC.CEqRegRuns.let_ (E := E) ih
  | congLetpair ih =>
    exact SSA.SC.CEqRegRuns.letpair (E := E) ih
  | congCase ih ih' =>
    exact SSA.SC.CEqRegRuns.case (E := E) ih ih'
  | congSletReg ih ih' =>
    exact SSA.SC.CEqRegRuns.slet (E := E) ih ih'
  | andBeta1 ih _ =>
    exact SSA.SC.CEqLabRuns.of_eq (E := E) hw ih.1 fun γ => CTm.den_fst_pair _ _ γ
  | andBeta2 ih _ =>
    exact SSA.SC.CEqLabRuns.of_eq (E := E) hw ih.1 fun γ => CTm.den_snd_pair _ _ γ
  | andEta ih _ =>
    exact SSA.SC.CEqLabRuns.of_eq (E := E) hw ih.1 fun γ => CTm.den_pair_eta _ γ
  | topEta ih _ =>
    exact SSA.SC.CEqLabRuns.of_eq (E := E) hw ih.1 fun γ => CTm.den_top_eta _ .top γ
  | arrEta ih _ =>
    exact SSA.SC.CEqLabRuns.of_eq (E := E) hw ih.1 fun γ => CTm.den_lam_eta _ γ
  | stoupBetaLab ih _ =>
    exact SSA.SC.CEqLabRuns.of_eq (E := E) hw ih.1 fun γ => CTm.den_slet_beta _ _ γ
  | @arrBeta _ _ _ _ _ _ _ _ _ r v ih _ =>
    exact SSA.SC.CEqRegRuns.of_eq (E := E) hw ih.1 fun γ _ => CTm.den_app_lam r v γ
  | @letBeta _ _ _ _ _ _ _ _ _ r v ih _ =>
    exact SSA.SC.CEqRegRuns.of_eq (E := E) hw ih.1 fun γ _ => CTm.den_let_beta r v γ
  | @prodBeta _ _ _ _ _ _ _ _ _ _ r v w ih _ =>
    exact SSA.SC.CEqRegRuns.of_eq (E := E) hw ih.1 fun γ _ => CTm.den_pair_beta r v w γ
  | @prodEta _ _ _ _ _ _ _ _ _ _ r v ih _ =>
    exact SSA.SC.CEqRegRuns.of_eq (E := E) hw ih.1 fun γ _ => CTm.den_letpair_eta r v γ
  | @sumBetaL _ _ _ _ _ _ _ _ _ _ v r₁ r₂ ih _ =>
    exact SSA.SC.CEqRegRuns.of_eq (E := E) hw ih.1 fun γ _ => CTm.den_case_inl v r₁ r₂ γ
  | @sumBetaR _ _ _ _ _ _ _ _ _ _ v r₁ r₂ ih _ =>
    exact SSA.SC.CEqRegRuns.of_eq (E := E) hw ih.1 fun γ _ => CTm.den_case_inr v r₁ r₂ γ
  | @sumEta _ _ _ _ _ _ _ _ _ _ v r ih _ =>
    exact SSA.SC.CEqRegRuns.of_eq (E := E) hw ih.1 fun γ _ => CTm.den_case_eta v r γ
  | @stoupBetaReg _ _ _ _ _ _ _ _ _ t r ih _ =>
    exact SSA.SC.CEqRegRuns.of_eq (E := E) hw ih.1 fun γ _ => CTm.den_slet_beta t r γ
  | @zeroEta _ _ _ _ _ _ _ _ r r' u ih _ =>
    exact SSA.SC.CEqRegRuns.of_eq (E := E) hw ih.1 fun γ _ => CTm.den_zero_eta u r r' γ
  | rewrite r hvw ih _ =>
    exact SSA.SC.CEqRegRuns.of_eq (E := E) hw ih.1 fun γ hne => CTm.den_rewrite r (hvw γ hne)
  | fixBeta ih _ =>
    exact SSA.SC.CEqLabRuns.of_eq (E := E) hw ih.1 fun γ => CTm.den_fix_beta _ _ γ
  | fixNat ih _ =>
    exact SSA.SC.CEqLabRuns.of_eq (E := E) hw ih.1 fun γ => CTm.den_fix_nat _ _ _ γ
  | fixDiag ih _ =>
    exact SSA.SC.CEqLabRuns.of_eq (E := E) hw ih.1 fun γ => CTm.den_fix_diag _ _ γ
  | fixUnique ρ hρ hwf ihs iht ih =>
    exact SSA.SC.CEqLabRuns.fixUnique (E := E) hw ρ hρ hwf ihs.1 iht.1 ih
  | ghostAssnObserve r hPP' ih =>
    obtain rfl := Assn.ext hPP'
    exact SSA.SC.CEqRegRuns.refl (E := E) hw ih.1

  | det _ _ hr det _ absorption =>
    obtain ⟨v,v',le⟩ := (ceqReg_pool_runs_le_iff' he hi hw h0 hl).mp absorption
    have rev := Reserved.reverse he hi hw hl h0 le hr.2 (𝓔.has_fx.mpr det) check
    exact (ceqReg_pool_runs_iff_le he hi hw h0 hl).mpr
      ⟨absorption, (ceqReg_pool_runs_le_iff' he hi hw h0 hl).mpr ⟨v',v,rev⟩⟩
  | law _ _ hr hs =>
    rcases check with agree | tree
    · exact agree.ceqReg he hi hw h0 hr.1 hs.1
    · exact (ceqReg_pool_runs_iff hw).mpr ⟨hr.1,hs.1,poolEqAt_of_runs hr.1 hs.1 tree⟩
  | _ => first | exact False.elim check | exact (eq trivial).elim

end SSA.RunEffects.Judgment.Proofs
