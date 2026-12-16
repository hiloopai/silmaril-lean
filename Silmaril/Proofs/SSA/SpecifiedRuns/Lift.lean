module

public import Silmaril.SSA.SpecifiedRuns.Lift.Defs

/-!
# Semantic transport for lifted operation specifications

New Silmaril bridge using Neel Krishnaswami’s exchange lemmas from
`ssa-v2`, `Generic/Calculus/Conc/OpLift.lean` at `db2bf41d`.
-/

public section

namespace SSA.SpecifiedRuns.Proofs

open Nom SepAlg Designated.Ref Designated.SC
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Es : EffSem I}
  {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {R : Bool → Ref.CRuleD16 → Prop}

/-- At a lift, the exchanged frame can be replaced by the original weakened
frame in the semantic premises of an operation. No rule of consequence is needed. -/
theorem step_of_lift (𝒮 : Safety.Moded T Sg) {c : Ref.CRuleD16} {j : CJudg T 𝓔}
    (h : Specified.Ref.CStep Sg.lift 𝓔 Ax (DesignatedRuns.TyMeaning 𝒮 Es) c j) :
    CStep Sg 𝓔 Ax (DesignatedRuns.TyMeaning 𝒮 Es) c j := by
  cases h with
  | op μ a v e _ hx ih =>
    exact .op μ v e ⟨ih.1.conseq (Spec.lift_post_entails hx),
      ih.2.conseq (Spec.lift_post_entails hx)⟩
  | opFresh μ a v e hf _ hx ih =>
    exact .opFresh μ v e hf ⟨ih.1.conseq (Spec.lift_post_entails_fresh hx),
      ih.2.conseq (Spec.lift_post_entails_fresh hx)⟩
  | congOp a v e _ _ _ => exact .congOp v e trivial
  | congOpFresh a v e hf _ _ _ => exact .congOpFresh v e hf trivial
  | _ => rule_by_tag SSA.Designated.Ref.CStep <;> assumption

end SSA.SpecifiedRuns.Proofs
