module

public import Silmaril.SSA.RunEffectRules.Typing.Thms
public import Silmaril.SSA.RunEffectRules.Equations.Thms

import Silmaril.Proofs.SSA.RunEffectRules.Derivation

/-! Rule induction for Neel Krishnaswami's four concurrent judgments.
The equality flags denote the same pool relation. -/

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

variable {R : Bool → SSA.Ref.CRuleD16 → Prop}

/-- Reuse checked instances under a larger permission set. -/
theorem mono {R' : Bool → SSA.Ref.CRuleD16 → Prop} (le : ∀ b c, R b c → R' b c)
    (d : CheckedOn Sg 𝓔 Ax R a) : CheckedOn Sg 𝓔 Ax R' a :=
  Proofs.mono le d

theorem erase (d : CheckedOn Sg 𝓔 Ax R a) : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R a :=
  Proofs.erase d

theorem checked (rules : Admissible Sg 𝓔 Ax R) (d : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R a) :
    CheckedOn Sg 𝓔 Ax R a :=
  Proofs.checked rules d

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
  (spec : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
include he hi hw hl h0 spec
variable (act : 𝓔.ActValid)
include act

/-- One checked step, assuming the semantic judgments at its premises. -/
theorem sound_step {X : CJudg T 𝓔 → Prop} (h : RunOrder.Ref.CStep Sg.lift 𝓔 Ax X c a)
    (check : Guard c a) (premises : ∀ j, X j → Meaning j) : Meaning a :=
  Proofs.sound_step he hi hw hl h0 spec act h check premises

/-- Per-application checks suffice even when the whole rule set is not admissible. -/
theorem sound_checked (d : CheckedOn Sg 𝓔 Ax R a) : Meaning a :=
  Proofs.sound_checked he hi hw hl h0 spec act d

/-- In particular eqEffectReg and eqEffectLab are ordinary rules.
There is no KeepsEff or conversion from run validity to SafeD. -/
theorem sound (rules : Admissible Sg 𝓔 Ax R) (d : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R a) : Meaning a :=
  Proofs.sound he hi hw hl h0 spec act rules d

end SSA.RunEffects.Judgment
