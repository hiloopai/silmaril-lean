module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Replay
public import Silmaril.SSA.Krishnaswami.Thread.PoolForget.Thms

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

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q]

namespace Proofs

theorem before_fewer {π : FinPerm A} {s t : State S E} (h : BeforeForget M sem E π s)
    (sub : t.1 ⊆ s.1) (eq : t.2 = s.2) : BeforeForget M sem E π t := by
  induction h generalizing t with
  | @pre s w sh e _ ih =>
    have both : Shared π t := by simpa only [Shared, eq] using sh
    rcases e with h | ⟨b, h⟩
    · obtain ⟨v, edge, sub, eq⟩ := fewer_sim.step _ _ _ ⟨sub, eq⟩ h
      exact .pre both (.inl edge) (ih sub eq)
    · obtain ⟨b', v, edge, _, sub, eq⟩ := fewer_sim.move _ _ _ _ ⟨sub, eq⟩ h
      exact .pre both (.inr ⟨b', edge⟩) (ih sub eq)
  | @touch s b w sh e tail =>
    have both : Shared π t := by simpa only [Shared, eq] using sh
    obtain ⟨U, rest⟩ := t
    change rest = s.2 at eq
    subst rest
    cases e with
    | @mk D σ σ' q q' B N l z fit m mv fit' apart =>
      have le : U ∪ N ∪ supp z.1 ⊆ D ∪ N ∪ supp z.1 :=
        Finset.union_subset_union_left (Finset.union_subset_union_left sub)
      exact .touch both (EMove.mk fit m mv fit' (apart.mono_right (Finset.union_subset_union_left sub)))
        (fewer_sim.inf (u := (D ∪ N ∪ supp z.1, σ', q')) ⟨le, rfl⟩ tail)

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

-- Each probe is chosen from an unbounded supply for that atom.
-- No uniform infinite reserve or common bound on future allocations is needed.
theorem probes {s : State S E} (I : Finset A) (inside : I ⊆ s.1)
    (supply : ∀ i ∈ I, ∀ V : Finset A, s.1 ⊆ V →
      ∃ j ∉ V, ¬ BeforeForget M sem E (FinPerm.swap i j) (insert j s.1, s.2)) :
    ∃ (R : Finset A) (ps : List (FinPerm A)), Disjoint R s.1 ∧
      (∀ π ∈ ps, ∀ ρ ∈ ps, Commute π ρ) ∧ (∀ π ∈ ps, ∀ a ∉ I ∪ R, π a = a) ∧
      (∀ i ∈ I, ps.prod i ∈ R) ∧ (∀ π ∈ ps, ¬ BeforeForget M sem E π (s.1 ∪ R, s.2)) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨∅, [], by simp⟩
  | @insert a I ha ih =>
    obtain ⟨ad, sub⟩ := Finset.insert_subset_iff.mp inside
    obtain ⟨R, ps, apart, comm, fix, hits, ok⟩ := ih sub (fun i hi => supply i (Finset.mem_insert_of_mem hi))
    obtain ⟨b, hb, no⟩ := supply a (Finset.mem_insert_self _ _) (s.1 ∪ R) Finset.subset_union_left
    have ar : a ∉ R := fun m => Finset.disjoint_left.mp apart m ad
    have br : b ∉ R := fun m => hb (Finset.mem_union_right _ m)
    have bd : b ∉ s.1 := fun m => hb (Finset.mem_union_left _ m)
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
    · intro π hp c
      rcases List.mem_cons.mp hp with rfl | hp
      · apply no
        exact before_fewer c (Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
          Finset.subset_union_left) rfl
      · exact ok π hp (before_fewer c (Finset.union_subset_union_right (Finset.subset_insert _ _)) rfl)

end Proofs
end SSA.Pool.UniformSwap.Contact
