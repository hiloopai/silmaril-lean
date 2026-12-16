module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyOpX.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.SafetyOpX

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/SafetyOpX.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

namespace SafeRel

variable {T : ThrModel I 𝒩} (R : SafeRel T)

/-- At the lift of a specification about the state, (op-x) is (op). -/
theorem opXAt_lift_iff {f : S.EOp} (sp : Spec I f) (fr : Prop) :
    R.OpXAt (sp.lift T) fr ↔ R.OpAt sp fr :=
  proof_opXAt_lift_iff R sp fr

end SafeRel

end Ref

end SSA.Designated
