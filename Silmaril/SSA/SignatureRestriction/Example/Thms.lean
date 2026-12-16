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

/-- Both coin instructions agree even as segments beside named observers. -/
theorem coins_inner : TEqAt exits (coin false) (coin true) .emp :=
  Proofs.coins_inner

local notation "coinMap" => actions (B := baseDes) merge heap rfl rfl
local notation "coinReplies" => actionReplies (B := baseDes) merge heap rfl rfl
local notation "Result" => model.lab (LTy.arr (Ty.sum Ty.unit Ty.unit))

local notation "emptyPart" => (SepAlg.emp (self := NomSepAlg.toSepAlg ℕ) : Part ℕ (Heap ℕ) (SSA.Std.Fml ℕ))

/-- A fork tests its new thread id against atom zero to pick a coin.
Merging the opcodes hides that atom, so equality at the type in the image
does not imply source safety at the empty known set. -/
theorem root_support_matters :
    ∃ t : thr.Tr Result, Supports (↑({0} : Finset ℕ) : Set ℕ) t ∧
      ¬ model.Mt.SafeDRev thr.sem (fun _ => Set.univ) (fun _ => ∅) ∅ t emptyPart ∧
      heap.Mt.TEqRev std.sem (fun _ => Set.univ) (fun _ => ∅) ∅
        (Tree.relabel coinMap coinReplies t) (Tree.relabel coinMap coinReplies t) emptyPart :=
  Proofs.root_support_matters

end SSA.SignatureRestriction
