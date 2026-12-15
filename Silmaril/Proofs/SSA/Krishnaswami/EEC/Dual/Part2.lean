module

public import Silmaril.SSA.Krishnaswami.EEC.Dual.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/Dual.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

namespace EEC

variable {S : Sig}

@[local simp] theorem Subst.proof_dv_cons {Γ Γ' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ')
    (v : Val S Γ' A) : (σ.cons v).dv = σ.dv.cons v.dv :=
  Subst.ext_dv (Γ := A :: Γ) fun _ x => by
    rw [Subst.dv_apply]
    cases x with
    | z => rfl
    | s x =>
      show (σ x).dv = σ.dv x.dv
      rw [Subst.dv_apply]

@[local simp] theorem Subst.proof_dv_pair {Γ : Ctx S} {A B : VTy S.Base} :
    (Subst.pair : Subst (.prod A B :: Γ) (B :: A :: Γ)).dv = Subst.pair :=
  Subst.ext_dv (Γ := .prod A B :: Γ) fun _ x => by
    rw [Subst.dv_apply]
    cases x with
    | z => rfl
    | s x => rfl

end EEC

end SSA
