module

public import Silmaril.SSA.Refinement.OpenLock.Defs
import Silmaril.Proofs.SSA.Refinement.OpenLock.Fit
import Silmaril.Proofs.SSA.Refinement.OpenLock.Names
import Silmaril.Proofs.SSA.Refinement.OpenLock.Pair
import Silmaril.Proofs.SSA.Refinement.OpenLock.Single

/-! Instantiate the fifth clause at fitting, named starts. -/

public section

namespace SSA.Refinement.OpenLock.Proofs

universe u
open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {K H D : Finset A} {R : F} {ℓ m t : A} {sem : F → Set (Part A W F)}

variable [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {E : Pool.Env A W F X}
  {T : Tbl A W F} {p g g' : Part A W F} {r : Tree (thrSigF A F S).R X}
variable [∀ k, Nominal A (S.Arg k)] [Nominal A X]
open Observations

theorem pair_not_le (pr : Precise sem R) (ok : emp ∈ sem R) (ne : ℓ ≠ m) :
    ¬ Order M sem {dead} (fun _ => ∅) D (pair ℓ m r) (pair m ℓ r) (shares W {ℓ, m} ∅ R) := by
  intro le
  let B := D ∪ {ℓ, m} ∪ supp R
  have ht : ℓ ∈ B := by simp [B]
  have sub : {ℓ, m} ⊆ B := Finset.subset_union_right.trans Finset.subset_union_left
  have st := rival_start (W := W) (X := X) (R := R) ht sub Finset.subset_union_right
  obtain ⟨left, right, _⟩ := pair_test (M := M) (t := ℓ) (D := B) (r := r) pr ok ne
  exact right (le.extra _ B _ _ _ _ (Finset.subset_union_left.trans Finset.subset_union_left)
    st (fun _ => rfl) (fits pr (fun _ _ _ => ok) ℓ _) dead rfl _ left)

theorem single_not_le (pr : Precise sem R) (x : X) :
    ¬ Order M sem {dead} (fun _ => ∅) D (acquireN ℓ r) (Tree.ret x) (shares W {ℓ} ∅ R) := by
  intro le
  let B := D ∪ {ℓ} ∪ supp R
  have ht : ℓ ∈ B := by simp [B]
  have sub : {ℓ} ⊆ B := Finset.subset_union_right.trans Finset.subset_union_left
  have st := holder_start (W := W) (X := X) (R := R) ht sub Finset.subset_union_right
  obtain ⟨left, _, right⟩ := single_test (M := M) (t := ℓ) (ℓ := ℓ) (D := B) (r := r) pr x
  exact right (le.extra _ B _ _ _ _ (Finset.subset_union_left.trans Finset.subset_union_left)
    st (fun _ => rfl) (fits pr (fun _ h no => (no h).elim) ℓ _) dead rfl _ left)

end SSA.Refinement.OpenLock.Proofs
