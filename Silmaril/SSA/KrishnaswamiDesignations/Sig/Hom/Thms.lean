module

public import Silmaril.SSA.Krishnaswami9BA.Sig.Hom.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Flip.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/Hom.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA

open _root_.SSA.Ref

namespace Sig.Hom

variable {S S' S'' : Sig}

/-- The image of the designated names of the thread layer. -/
@[reducible]
def thr (h : Sig.Hom S S') (𝒩 : S.ThrDes) : S'.ThrDes := ⟨h.base 𝒩.tid, h.base 𝒩.lck⟩

end Sig.Hom

end SSA
