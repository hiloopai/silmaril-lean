module

public import Silmaril.SSA.SignatureRestriction.Example.Defs
public import Silmaril.SSA.SignatureRestriction.SC.Thms

/-! Concrete checks on the standard heap and the observation policy. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom Designated.Ref Designated.SC Coins
open scoped ProdAlg

local notation "mapped" => term (B := baseDes) (N := thrDes) merge heap rfl rfl std

theorem different : coin false ≠ coin true := by
  intro e
  cases e

theorem same_image : mapped (coin false) = mapped (coin true) := by
  simp only [coin, term, SignatureTransport.Annotations.term]
  rfl

theorem coins_equal : PoolEqAt (coin false) (coin true) .emp := by
  apply (poolEqAt_iff (N := thrDes) (B := baseDes) merge heap rfl rfl std _ _ _).mp
  erw [same_image, poolEqAt_iff_le]
  exact ⟨PoolLeAt.refl _ _, PoolLeAt.refl _ _⟩

theorem coin_valid : CValidReg exits (coin false) .emp := by
  intro γ q hq D _ _
  have he : (coin false).den γ = Tree.thrF (Tree.op model.flipS.ch) := by
    simp only [coin, CTm.den]
    refine Eq.trans ?_ (Tree.bind_ret (Tree.thrF (Tree.op model.flipS.ch)))
    apply congrArg (Tree.bind _)
    funext a
    exact congrArg Tree.ret (model.val_lg_z .nil γ a)
  rw [he]
  refine (model.flipS.safeD_flip (sem := thr.sem) (fun _ => ∅) D q.1).conseq ?_ (fun _ => subset_rfl)
  rintro _ ⟨_, p⟩ hp
  obtain rfl : p = q.1 := hp
  simp only [Assn.emp, Set.mem_singleton_iff] at hq
  subst q
  exact ⟨∅, rfl⟩

theorem coin_contract (k : Bool) : (Coins.spec k).Valid False := by
  refine spec_valid (k := k) (B := baseDes) merge heap rfl rfl ?_ id Designated.SC.Std.flipSpec_valid
  intro a b w hw
  refine ⟨PUnit.unit, hw, ?_, fun _ => subset_rfl⟩
  have hu : supp (𝔸 := ℕ) (PUnit.unit : PUnit) = ∅ :=
    Finset.subset_empty.mp (supp_subset (fun _ _ => rfl))
  have hb : supp (𝔸 := ℕ) b = ∅ :=
    Finset.subset_empty.mp (supp_subset (by intro π _; cases b <;> rfl))
  erw [hb]
  change supp (𝔸 := ℕ) (PUnit.unit : PUnit) ∪ supp (PUnit.unit : PUnit) ∪ supp w =
    supp (PUnit.unit : PUnit) ∪ ∅ ∪ supp w
  rw [hu]

/-- The original sequential reduct alone does not preserve observation permissions. -/
theorem guard_matters :
    let raw := closedModel.restrict merge baseDes rfl rfl
    let J := reduct (B := baseDes) merge closedModel rfl rfl
    ∃ P : Fam ℕ (J.ty .unit) (Heap ℕ), raw.Observable .unit P ∧ ¬ J.Observable .unit P := by
  exact ⟨⟨fun _ => Set.univ, ∅, fun _ _ _ => Set.smul_set_univ⟩, trivial, id⟩

end SSA.SignatureRestriction.Proofs
