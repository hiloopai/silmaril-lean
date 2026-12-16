module

public import Silmaril.SSA.SpecifiedRuns.Lift.Defs
import Silmaril.Proofs.SSA.SpecifiedRuns.Lift

/-!
# Semantic transport for lifted operation specifications

New Silmaril bridge using Neel Krishnaswami’s exchange lemmas from
`ssa-v2`, `Generic/Calculus/Conc/OpLift.lean` at `db2bf41d`.
-/

public section

namespace SSA.SpecifiedRuns

open Nom SepAlg Designated.Ref Designated.SC
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Es : EffSem I}
  {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {R : Bool → Ref.CRuleD16 → Prop}

/-- The safety clause is the same in either presentation of a lift. -/
theorem safeIn_ordinary (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (j : CJudg T 𝓔) :
    j.SafeIn (ordinary 𝒮) ↔ Specified.Ref.CJudg.SafeIn 𝒮 j := by cases j <;> rfl

/-- At a lift, the exchanged frame can be replaced by the original weakened
frame in the semantic premises of an operation. No rule of consequence is needed. -/
theorem step_of_lift (𝒮 : Safety.Moded T Sg) {c : Ref.CRuleD16} {j : CJudg T 𝓔}
    (h : Specified.Ref.CStep Sg.lift 𝓔 Ax (DesignatedRuns.TyMeaning 𝒮 Es) c j) :
    CStep Sg 𝓔 Ax (DesignatedRuns.TyMeaning 𝒮 Es) c j :=
  Proofs.step_of_lift 𝒮 h

end SSA.SpecifiedRuns
