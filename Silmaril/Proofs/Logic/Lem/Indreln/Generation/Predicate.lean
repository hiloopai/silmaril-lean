module

public import Silmaril.Logic.Lem.Indreln.Generation.Predicate.Defs
public import Silmaril.Logic.Lem.Indreln.Generation.Search.Thms
public import Silmaril.Logic.Lem.Indreln.Compile.Thms

public section

namespace Silmaril.Logic.Lem.Indreln.Generation.GroundPlan.Proofs

open Core

variable {F : Fragment} {n m : Nat} {σ : Signature n m} {T : TypeModel}
  {M : Model F} {B : Block F σ} (p : GroundPlan M B)

theorem accepts_iff (δ : TyEnv n) (i : Fin m) (xs : Args T σ δ i) :
    p.accepts δ i xs = true ↔ xs ∈ B.denotes M δ i := by
  have hc (r) (hr : r ∈ B.rules) : conjunctive r.premise = true := by
    let a : Args T σ δ r.head.rel := fun j => (((σ r.head.rel).types j).denote δ).point
    exact ((p.ranking δ).bound r hr _ (p.admits δ _ a)).1
  obtain ⟨ws, hw⟩ := terminates M (p.eqs δ) (p.ranking δ) _ _ (p.admits δ i xs) (Nat.lt_succ_self _)
  have hm (w : Witness T δ B i) : w ∈ ws ↔ check M (p.eqs δ) w = some xs := by
    rw [run_iff M (p.eqs δ) hw]
    exact ⟨fun ⟨_, h, he⟩ => h.trans (congrArg some he.symm), fun h => ⟨_, h, rfl⟩⟩
  rw [← exists_iff M (p.eqs δ) hc xs]
  simp only [← hm, accepts, hw, Except.toOption, Option.any]
  cases ws <;> simp

theorem model_eq : p.model = (Compile.definitions B).model (Compile.model M) := by
  classical
  funext s c δ
  cases c with
  | rel i =>
    change Curried.curry δ (σ i).types .bool (p.accepts δ i) =
      (Compile.declaration B i).value (Compile.model M) δ
    rw [Compile.value_eq]
    unfold characteristic
    congr 1
    funext xs
    exact Bool.eq_iff_iff.mpr ((accepts_iff p δ i xs).trans decide_eq_true_iff.symm)

end Silmaril.Logic.Lem.Indreln.Generation.GroundPlan.Proofs
