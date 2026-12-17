module

public import Silmaril.SSA.RunEffectRules.Composition.Thms
public import Silmaril.SSA.RunEffectRules.Invariance.Thms
public import Silmaril.SSA.RunEffectRules.Generators.Thms
public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.EffOrderGen.Thms
public import Silmaril.SSA.RunJudgments.Transfer.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Conc.EffOrderRules.Thms
public import Silmaril.SSA.RunEffects.Frame.Thms

import Silmaril.Proofs.SSA.RunEffectRules.Typing

/-! Adapt the typing cases of Neel Krishnaswami's SC/Conc/Sound to
the exit and tree clauses of invariant safety §7.1. -/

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

theorem typing_step (act : 𝓔.ActValid) (h : RunOrder.Ref.CStep Sg.lift 𝓔 Ax Meaning c a)
    (check : Guard c a) (ty : a.IsTy) : Meaning a :=
  Proofs.typing_step he hi hw hl h0 spec act h check ty

end SSA.RunEffects.Judgment
