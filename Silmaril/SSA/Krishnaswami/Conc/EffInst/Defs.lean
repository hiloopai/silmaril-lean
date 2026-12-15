module

public import Silmaril.SSA.Krishnaswami.Conc.Sound.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EffGen.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiRoEnd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffInst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The predicates of effects of a model (notes/concurrent/model.md 5.8, 5.12)

* `EffSem.std`: the three predicates on segments, in the machine of threads of a model: `Ψ_ro`,
  `Ψ_det` and `Ψ_nb`, each from the part in every frame.  They have the laws, and an end of a
  read-only segment is at the state of the entry.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- The predicate on segments of `π`, in the machine of threads. -/
def stdPsi (I : Model 𝔸 S W) : Pred → I.Mt.SegPred
  | .ro => Machine.psiRo I.Mt
  | .det => Machine.psiDet I.Mt
  | .nb => Machine.psiNb I.Mt

end Ref

end SSA
