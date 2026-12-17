module

public import Silmaril.SSA.TotalRunRules.Partial.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.SoundRunsOrder.Thms

/-! The enabled equation hypotheses of Neel Krishnaswami's simultaneous soundness theorem. -/

@[expose] public section

namespace SSA.TotalRunRules

open Designated Designated.Ref Designated.SC Nom SepAlg
open SSA.Ref (CRuleD16)
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation N}

/-- The five original hypotheses on the equation model. The restriction
on read-only strengthening is a separate syntactic test. -/
structure EquationLaws (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop)
    (E : Bool → SSA.SC.EqSemRuns T) : Prop where
  law : ∀ b, R b .law → V4b3f8f5b.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b
  le : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).InOrder
  det : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b)
  unif : ∀ b, R b .fixUnif → (E b).Unif
  unifN : ∀ b, R b .fixUnifN → (E b).UnifN

end SSA.TotalRunRules
