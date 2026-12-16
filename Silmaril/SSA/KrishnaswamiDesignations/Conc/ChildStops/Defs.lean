module

public import Silmaril.SSA.Krishnaswami9BA.Conc.ChildStops.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Term.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/ChildStops.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- No leaf `ret` of the denotation is below the child of a `fork`. -/
@[reducible]
def CSemStops (T : ThrModel I.toInterpretation 𝒩) (l : S.LTy) : (P : S.CTy) → CSem T l P → Prop
  | .lab _, f => ∀ e, Tree.ChildStops (f e)
  | .reg, c => Tree.ChildStops c

end Ref

end SSA.Designated
