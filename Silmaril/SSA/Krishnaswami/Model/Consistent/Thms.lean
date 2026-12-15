module

public import Silmaril.SSA.Krishnaswami.Model.Consistent.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.Consistent

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Consistent.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace TypeModel

variable (S : Sig) [IsEmpty S.POp]

/-- `ιl ()` and `ιr ()` are not provably equal. -/
theorem not_inl_eqv_inr :
    ¬ ((Tm.inl .unit : Tm S .imp [] (.sum .unit .unit)) ≈ Tm.inr .unit) :=
  proof_not_inl_eqv_inr S

end TypeModel

end SSA
