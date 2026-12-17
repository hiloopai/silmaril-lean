module

public import Silmaril.SSA.RunEffectRules.Typing.Thms
public import Silmaril.SSA.RunEffectRules.Equations.Thms

/-! Rule induction for Neel Krishnaswami's four concurrent judgments.
The equality flags denote the same pool relation. -/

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

variable {R : Bool → SSA.Ref.CRuleD16 → Prop}

/-- Reuse checked instances under a larger permission set. -/
theorem mono {R' : Bool → SSA.Ref.CRuleD16 → Prop} (le : ∀ b c, R b c → R' b c)
    (d : CheckedOn Sg 𝓔 Ax R a) : CheckedOn Sg 𝓔 Ax R' a := by
  induction d with
  | node permitted ok h _ ih => exact .node (le _ _ permitted) ok h ih

theorem erase (d : CheckedOn Sg 𝓔 Ax R a) : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R a := by
  induction d with
  | node permitted _ h _ ih => exact RunOrder.Ref.CStep.toOn permitted (h.mono ih)

theorem checked (rules : Admissible Sg 𝓔 Ax R) (d : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R a) :
    CheckedOn Sg 𝓔 Ax R a := by
  refine RunOrder.Ref.CDerOn.induction_step (motive := CheckedOn Sg 𝓔 Ax R) ?_ d
  intro c j ok step
  exact .node ok (rules c j ok (step.mono fun _ x => x.1)) step fun _ x => x.2

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
  (spec : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
include he hi hw hl h0 spec
variable (act : 𝓔.ActValid)
include act

/-- One checked step, assuming the semantic judgments at its premises. -/
theorem sound_step {X : CJudg T 𝓔 → Prop} (h : RunOrder.Ref.CStep Sg.lift 𝓔 Ax X c a)
    (check : Guard c a) (premises : ∀ j, X j → Meaning j) : Meaning a := by
  by_cases ty : a.IsTy
  · exact typing_step he hi hw hl h0 spec act (h.mono premises) check ty
  · exact equation_step he hi hw hl h0 spec (h.mono premises) check ty

/-- Per-application checks suffice even when the whole rule set is not admissible. -/
theorem sound_checked (d : CheckedOn Sg 𝓔 Ax R a) : Meaning a := by
  induction d with
  | node _ check step _ ih => exact sound_step he hi hw hl h0 spec act step check ih

/-- In particular eqEffectReg and eqEffectLab are ordinary rules.
There is no KeepsEff or conversion from run validity to SafeD. -/
theorem sound (rules : Admissible Sg 𝓔 Ax R) (d : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R a) : Meaning a := by
  exact sound_checked he hi hw hl h0 spec act (checked rules d)

end SSA.RunEffects.Judgment.Proofs
