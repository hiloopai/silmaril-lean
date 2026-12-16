module

public import Silmaril.SSA.MixedDerivations.Typing.Defs
import Silmaril.Proofs.SSA.MixedDerivations.Typing

public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.Ref
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {I : Ref.ModelD16 𝔸 S W} {T : ThrModelD16 I}
  {Sg : SpecsD16 I} {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T} {R : Bool → CRuleD16 → Prop}

/-- Safety alone for all typings, without an SC model, a semantics
of equality or sound effect predicates. Effect conversion retains
the original typing. Only read-only invariant strengthening can
consume an effect predicate to change the safety post. -/
theorem typing (J : Safety.Moded T Sg) (hr : R false .roInv → ReadBack J 𝓔 Ax R)
    {j : CJudg9BA T 𝓔} (h : CDerOn9BA Sg 𝓔 Ax R j) : j.IsTy → j.SafeIn J :=
  Proofs.SSA.MixedDerivations.typing J hr h

end Silmaril.SSA.MixedDerivations
