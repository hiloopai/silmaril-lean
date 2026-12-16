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
theorem typing (J : Safety.Moded T Sg) (hr : R false .roInv → ReadOrbit J 𝓔 Ax R)
    {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) : j.IsTy → j.SafeIn J :=
  Proofs.SSA.MixedDerivations.typing J hr h

/-- Returning the very same logical holding suffices. -/
theorem ReadBack.orbit {J : Safety.Moded T Sg} (h : ReadBack J 𝓔 Ax R) :
    ReadOrbit J 𝓔 Ax R :=
  Proofs.SSA.MixedDerivations.ReadBack.orbit h

/-- The orbit test is exact for typed tree safety. Necessity uses
the invariant rule with the orbit as assertion and an empty frame. -/
theorem typing_iff (J : Safety.Moded T Sg) :
    (∀ {j : CJudg T 𝓔}, CDerOn Sg 𝓔 Ax R j → j.IsTy → j.SafeIn J) ↔
      (R false .roInv → ReadOrbit J 𝓔 Ax R) :=
  Proofs.SSA.MixedDerivations.typing_iff J

/-- No flag or rule restrictions, for Krishnaswami's full calculus. -/
theorem typing_all_iff (J : Safety.Moded T Sg) :
    (∀ {j : CJudg T 𝓔}, CDer Sg 𝓔 Ax j → j.IsTy → j.SafeIn J) ↔
      ReadOrbit J 𝓔 Ax (fun _ _ => True) :=
  ⟨fun h => (typing_iff J).mp (fun {j} d => h (j := j) d.toCDer) trivial,
    fun hr {j} d => typing (j := j) J (fun _ => hr) d.toOn⟩

end Silmaril.SSA.MixedDerivations
