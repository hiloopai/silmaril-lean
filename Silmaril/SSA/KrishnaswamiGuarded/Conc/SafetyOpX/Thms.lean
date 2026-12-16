module

public import Silmaril.SSA.KrishnaswamiGuarded.Conc.SafetyOpX.Defs
import Silmaril.Proofs.SSA.KrishnaswamiGuarded.Conc.SafetyOpX

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/SafetyOpX.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

namespace SSA.Guarded

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 S W}

namespace SafeRel

variable {T : ThrModel I} (R : SafeRel T)

/-- At the lift of a specification about the state, (op-x) is (op). -/
theorem opXAt_lift_iff {f : S.EOp} (sp : Spec I f) (fr : Prop) :
    R.OpXAt (sp.lift T) fr ↔ R.OpAt sp fr :=
  proof_opXAt_lift_iff R sp fr

end SafeRel

end Ref

end SSA.Guarded
