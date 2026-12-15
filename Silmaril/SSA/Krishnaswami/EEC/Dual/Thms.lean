module

public import Silmaril.SSA.Krishnaswami.EEC.Dual.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.EEC.Dual.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/Dual.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

namespace EEC

variable {S : Sig}

@[simp] theorem Subst.dv_cons {Γ Γ' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ')
    (v : Val S Γ' A) : (σ.cons v).dv = σ.dv.cons v.dv :=
  Subst.proof_dv_cons σ v

@[simp] theorem Subst.dv_pair {Γ : Ctx S} {A B : VTy S.Base} :
    (Subst.pair : Subst (.prod A B :: Γ) (B :: A :: Γ)).dv = Subst.pair :=
  Subst.proof_dv_pair

end EEC

end SSA
