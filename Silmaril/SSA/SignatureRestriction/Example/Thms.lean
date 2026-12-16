module

public import Silmaril.SSA.SignatureRestriction.Example.Defs
public import Silmaril.SSA.SignatureRestriction.SC.Thms
import Silmaril.Proofs.SSA.SignatureRestriction.Example

/-! Concrete checks on the standard heap and the observation policy. -/

public section

namespace SSA.SignatureRestriction

open Nom Designated.Ref Designated.SC Coins
open scoped ProdAlg

local notation "mapped" => term (B := baseDes) (N := thrDes) merge heap rfl rfl std

theorem different : coin false ≠ coin true :=
  Proofs.different

theorem same_image : mapped (coin false) = mapped (coin true) :=
  Proofs.same_image

theorem coins_equal : PoolEqAt (coin false) (coin true) .emp :=
  Proofs.coins_equal

theorem coin_valid : CValidReg exits (coin false) .emp :=
  Proofs.coin_valid

theorem coin_contract (k : Bool) : (Coins.spec k).Valid False :=
  Proofs.coin_contract k

/-- The original sequential reduct alone does not preserve observation permissions. -/
theorem guard_matters :
    let raw := closedModel.restrict merge baseDes rfl rfl
    let J := reduct (B := baseDes) merge closedModel rfl rfl
    ∃ P : Fam ℕ (J.ty .unit) (Heap ℕ), raw.Observable .unit P ∧ ¬ J.Observable .unit P :=
  Proofs.guard_matters

end SSA.SignatureRestriction
