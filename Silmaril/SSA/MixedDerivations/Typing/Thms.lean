module

public import Silmaril.SSA.MixedDerivations.Typing.Defs
import Silmaril.Proofs.SSA.MixedDerivations.Typing

public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom
open SSA.Ref (CRuleD16)
open SSA.Guarded.Ref
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {I : Interpretation 𝔸 S W} {T : ThrModel I}
  {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop}

/-- Safety alone for all typings, without an SC model, a semantics
of equality or sound effect predicates. Effect conversion retains
the original typing. Only read-only invariant strengthening can
consume an effect predicate to change the safety post. -/
theorem typing (J : Safety.Moded T Sg) (hr : R false .roInv → ReadBack J 𝓔 Ax R)
    {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) : j.IsTy → j.SafeIn J :=
  Proofs.SSA.MixedDerivations.typing J hr h

end Silmaril.SSA.MixedDerivations
