module

public import Silmaril.SSA.TypedCompleteness.Complete.Defs

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Complete.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

variable {B C D : Finset N}

-- Match the symmetric difference while leaving every other name
-- alone. Only fresh names absent from the result need this repair.
omit [Infinite N] in
private theorem adjust (hc : B.card = C.card) (h : ∀ x ∈ D, x ∈ B ↔ x ∈ C) :
    ∃ π : FinPerm N, B.map π.toEmbedding = C ∧ ∀ x ∈ D, π x = x := by
  let e := Finset.equivOfCardEq (Finset.card_sdiff_comm hc)
  let f (x : N) := if hx : x ∈ B \ C then (e ⟨x, hx⟩).val else x
  have hf (x : N) (hx : x ∈ B \ C) : f x = (e ⟨x, hx⟩).val := dite_eq_left hx
  have hm (x : N) (hx : x ∈ B \ C) : f x ∈ C \ B := by
    rw [hf x hx]
    exact (e ⟨x, hx⟩).property
  obtain ⟨π, hp, hfix⟩ := exists_perm_extend (B \ C) f (by
    intro x hx y hy eq
    rw [hf _ hx, hf _ hy] at eq
    exact congrArg Subtype.val (e.injective (Subtype.ext eq)))
  have fixed (x : N) (he : x ∈ B ↔ x ∈ C) : π x = x := by
    refine hfix x (by simp [he]) ?_
    intro y hy eq
    have h' := hm y hy
    rw [eq, Finset.mem_sdiff] at h'
    exact h'.2 (he.mpr h'.1)
  refine ⟨π, Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map, hc]), fun x hx => fixed x (h x hx)⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  change π y ∈ C
  by_cases hh : y ∈ C
  · rwa [fixed y ⟨fun _ => hh, fun _ => hy⟩]
  have hh' := Finset.mem_sdiff.mpr ⟨hy, hh⟩
  rw [hp y hh']
  exact (Finset.mem_sdiff.mp (hm y hh')).1

-- Equality of restricted results matches only live names. Equal
-- reservation counts let us also match every dead binder.
theorem align {X : Type} [Nominal N X] {a b : X} (hc : B.card = C.card)
    (eq : Res.mk B a = Res.mk C b) (hb : Disjoint B D) (hd : Disjoint C D) :
    ∃ π : FinPerm N, π • a = b ∧ B.map π.toEmbedding = C ∧ ∀ x ∈ D, π x = x := by
  obtain ⟨π, he, fix, _, hbound⟩ := Res.exists_perm_of_mk_eq eq D hb hd
  let F := B.map π.toEmbedding
  have h (x : N) (hx : x ∈ D ∪ supp b) : x ∈ F ↔ x ∈ C := by
    rcases Finset.mem_union.mp hx with hx | hx
    · have h₁ : x ∉ B := Finset.disjoint_right.mp hb hx
      have h₂ : x ∉ C := Finset.disjoint_right.mp hd hx
      have eh : x ∉ F := by
        rw [← fix x hx]
        simpa [F, FinPerm.mem_map] using h₁
      exact iff_of_false eh h₂
    rw [← he, supp_smul] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change π y ∈ F ↔ π y ∈ C
    simpa [F, FinPerm.mem_map] using hbound y hy
  obtain ⟨ρ, hm, hfix⟩ := adjust (B := F) (by rw [Finset.card_map, hc]) h
  refine ⟨ρ * π, ?_, ?_, ?_⟩
  · rw [mul_smul, he]
    exact smul_eq_of_fixes_supp (fun x hx => hfix x (Finset.mem_union_right _ hx))
  · rw [← hm, Finset.map_map]
    rfl
  · intro x hx
    change ρ (π x) = x
    rw [fix x hx, hfix x (Finset.mem_union_left _ hx)]

end SSA.TypedCompleteness.Complete.Proofs
