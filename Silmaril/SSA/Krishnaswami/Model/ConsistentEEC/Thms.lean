module

public import Silmaril.SSA.Krishnaswami.Model.ConsistentEEC.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.ConsistentEEC

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/ConsistentEEC.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace TypeModel

open EEC

variable (S : Sig) [IsEmpty S.POp]

/-- `F (ιl ())` and `F (ιr ())` are not provably equal. -/
theorem not_inl_ceq_inr :
    ¬ CEq Side.none
      (Cmp.tens (.inl .unit) .star : Cmp S [] none (.F (.sum .unit .unit)))
      (Cmp.tens (.inr .unit) .star) :=
  proof_not_inl_ceq_inr S

end TypeModel

end SSA
