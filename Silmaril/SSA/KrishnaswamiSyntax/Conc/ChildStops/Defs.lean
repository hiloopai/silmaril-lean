module

public import Silmaril.SSA.Krishnaswami9BA.Conc.ChildStops.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.Term.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/ChildStops.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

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

end SSA.Interpreted
