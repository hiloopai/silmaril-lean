module

public import Silmaril.SSA.Krishnaswami.Trans.Embed.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/Embed.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

namespace EEC

theorem proof_ofLTy_car {B : Type} : (L : SSA.LTy B) → (ofLTy L).car = ofTy L.erase
  | .arr _ => rfl
  | .prod L M => by
    show VTy.sum (ofLTy L).car (ofLTy M).car = VTy.sum (ofTy L.erase) (ofTy M.erase)
    rw [proof_ofLTy_car L, proof_ofLTy_car M]
  | .top => rfl

end EEC

end SSA
