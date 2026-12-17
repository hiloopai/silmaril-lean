module

public import Silmaril.SSA.RunEffectRules.Derivation.Defs
public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolUnifEqRuns.Thms
public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqCongRuns.Thms
public import Silmaril.SSA.RunEffectRules.Choice.Thms
public import Silmaril.SSA.RunCong.ThreadLaws.Thms
public import Silmaril.SSA.RunEffects.Structural.Thms

import Silmaril.Proofs.SSA.RunEffectRules.Equations

/-! The equality cases of Neel Krishnaswami's SC/Conc/Sound, specialized
to his equality on valid runs, with §7 run effects in the premises. -/

public section

namespace SSA.RunEffects.Judgment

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
    (check : Guard c a) (eq : ¬ a.IsTy) : Meaning a :=
  Proofs.equation_step he hi hw hl h0 spec h check eq

end SSA.RunEffects.Judgment
