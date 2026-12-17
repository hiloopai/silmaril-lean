module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Replay

/-!
# Fresh probes for a finite set of private names

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his loop rule at `e71045f52a7cb656dc32970dc2fde64ac5a110ec`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A]

namespace Proofs

omit [Infinite A] in
private theorem comm_swap {a b : A} {π : FinPerm A} (ha : π a = a) (hb : π b = b) :
    Commute (FinPerm.swap a b) π := by
  apply FinPerm.ext
  intro i
  rw [FinPerm.mul_apply, FinPerm.mul_apply]
  by_cases ia : i = a
  · rw [ia, ha, FinPerm.swap_apply_left, hb]
  by_cases ib : i = b
  · rw [ib, hb, FinPerm.swap_apply_right, ha]
  rw [FinPerm.swap_apply_of_ne_of_ne ia ib, FinPerm.swap_apply_of_ne_of_ne
    (fun h => ia (π.injective (h.trans ha.symm))) (fun h => ib (π.injective (h.trans hb.symm)))]

-- Use disjoint transpositions so that each can be retired independently.
theorem probes (D I : Finset A) (inside : I ⊆ D) :
    ∃ (R : Finset A) (ps : List (FinPerm A)), Disjoint R D ∧
      (∀ π ∈ ps, ∀ ρ ∈ ps, Commute π ρ) ∧ (∀ π ∈ ps, ∀ a ∉ I ∪ R, π a = a) ∧
      (∀ i ∈ I, ps.prod i ∈ R) ∧ (∀ π ∈ ps, ∃ i ∈ I, i ∈ D ∧ ∃ j ∈ R, π = FinPerm.swap i j) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨∅, [], by simp⟩
  | @insert a I ha ih =>
    obtain ⟨ad, sub⟩ := Finset.insert_subset_iff.mp inside
    obtain ⟨R, ps, apart, comm, fix, hits, ok⟩ := ih sub
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (D ∪ R)
    have ar : a ∉ R := fun m => Finset.disjoint_left.mp apart m ad
    have br : b ∉ R := fun m => hb (Finset.mem_union_right _ m)
    have bd : b ∉ D := fun m => hb (Finset.mem_union_left _ m)
    have fa : ∀ π ∈ ps, π a = a := fun π h => fix π h a (by simp [ha, ar])
    have fb : ∀ π ∈ ps, π b = b := fun π h =>
      fix π h b fun m => hb (Finset.union_subset_union_left sub m)
    let ρ := FinPerm.swap a b
    refine ⟨insert b R, ρ :: ps, Finset.disjoint_insert_left.mpr ⟨bd, apart⟩, ?_, ?_, ?_, ?_⟩
    · intro π hp γ hg
      rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hg with rfl | hg
      · exact Commute.refl _
      · exact comm_swap (fa γ hg) (fb γ hg)
      · exact (comm_swap (fa π hp) (fb π hp)).symm
      · exact comm π hp γ hg
    · intro π hp k hk
      simp only [Finset.mem_union, Finset.mem_insert, not_or] at hk
      rcases List.mem_cons.mp hp with rfl | hp
      · exact FinPerm.swap_apply_of_ne_of_ne hk.1.1 hk.2.1
      · exact fix π hp k (by simp [hk.1.2, hk.2.2])
    · intro k hk
      rw [List.prod_cons, FinPerm.mul_apply]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [product_fixes_name _ _ fa, show ρ k = b from FinPerm.swap_apply_left _ _]
        exact Finset.mem_insert_self _ _
      have m := hits k hk
      have keep : ρ (ps.prod k) = ps.prod k := FinPerm.swap_apply_of_ne_of_ne
        (fun e => ar (e ▸ m)) (fun e => br (e ▸ m))
      rw [keep]
      exact Finset.mem_insert_of_mem m
    · intro π hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨a, Finset.mem_insert_self _ _, ad, b, Finset.mem_insert_self _ _, rfl⟩
      · obtain ⟨i, hi, hd, j, hj, eq⟩ := ok π hp
        exact ⟨i, Finset.mem_insert_of_mem hi, hd, j, Finset.mem_insert_of_mem hj, eq⟩

end Proofs
end SSA.Pool.UniformSwap.Contact
