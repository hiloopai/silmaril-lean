module

public import Silmaril.SSA.DesignatedRuns.Transfer.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.OpLift.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.SafetyRuns.Thms

/-!
# Semantic transport for lifted operation specifications

New Silmaril bridge using Neel Krishnaswami’s exchange lemmas from
`ssa-v2`, `Generic/Calculus/Conc/OpLift.lean` at `db2bf41d`.
-/

@[expose] public section

namespace SSA.SpecifiedRuns

open Nom SepAlg Designated.Ref Designated.SC
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Es : EffSem I}
  {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {R : Bool → Ref.CRuleD16 → Prop}

/-- Forget the exchange form of the operation clause at a lifted specification.
Both modes retain their underlying relations and the same forgetting law. -/
def ordinary (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) : Safety.Moded T Sg where
  rel μ := { 𝒮.rel μ with
    op := fun f => (SafeRel.opXAt_lift_iff _ _ _).1 ((𝒮.rel μ).op f) }
  forget := 𝒮.forget

end SSA.SpecifiedRuns
