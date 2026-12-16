module

public import Silmaril.SSA.Krishnaswami9BA.Conc.ChildStops.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.Term.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/ChildStops.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

namespace SSA.Guarded

open _root_.SSA.Ref

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

/-- No leaf `ret` of the denotation is below the child of a `fork`. -/
@[reducible]
def CSemStops (T : ThrModel I.toInterpretation) (l : S.LTy) : (P : S.CTy) → CSem T l P → Prop
  | .lab _, f => ∀ e, Tree.ChildStops (f e)
  | .reg, c => Tree.ChildStops c

end Ref

end SSA.Guarded
