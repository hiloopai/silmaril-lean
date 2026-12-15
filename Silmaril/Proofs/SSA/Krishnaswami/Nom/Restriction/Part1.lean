module

public import Silmaril.SSA.Krishnaswami.Nom.Support.Thms
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Embedding.Basic

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Nom/Restriction.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Nom

open Equiv

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X : Type*} [Nominal 𝔸 X]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_mem_map_perm {π : FinPerm 𝔸} {B : Finset 𝔸} {a : 𝔸} :
    a ∈ B.map π.toEmbedding ↔ π⁻¹ a ∈ B :=
  FinPerm.mem_map

theorem proof_exists_fresh_swap (B D : Finset 𝔸) :
    ∃ ρ : FinPerm 𝔸, (∀ a, a ∉ B → a ∉ B.map ρ.toEmbedding → ρ a = a) ∧
      Disjoint (B.map ρ.toEmbedding) D := by
  let T : Finset 𝔸 := D ∪ B
  have : Infinite {a // a ∉ T} := (T.finite_toSet.infinite_compl).to_subtype
  obtain ⟨g⟩ : Nonempty ({a // a ∈ B} ↪ {a // a ∉ T}) :=
    ⟨(Fintype.equivFin {a // a ∈ B}).toEmbedding.trans
      (Fin.valEmbedding.trans (Infinite.natEmbedding {a // a ∉ T}))⟩
  let f : 𝔸 → 𝔸 := fun a => if h : a ∈ B then (g ⟨a, h⟩ : 𝔸) else a
  have hfB : ∀ a (h : a ∈ B), f a = g ⟨a, h⟩ := fun a h => by simp [f, h]
  have hfT : ∀ a ∈ B, f a ∉ T := fun a h => by rw [hfB a h]; exact (g ⟨a, h⟩).2
  have hinj : Set.InjOn f (B : Set 𝔸) := by
    intro a ha b hb hab
    rw [hfB a ha, hfB b hb] at hab
    exact congrArg Subtype.val (g.injective (Subtype.ext hab))
  obtain ⟨ρ, h1, h2⟩ := exists_perm_extend B f hinj
  refine ⟨ρ, fun a ha ha' => ?_, ?_⟩
  · refine h2 a ha fun b hb hba => ha' ?_
    rw [proof_mem_map_perm, ← hba, ← h1 b hb, FinPerm.inv_apply_self]
    exact hb
  · rw [Finset.disjoint_left]
    intro a ha haD
    rw [proof_mem_map_perm] at ha
    have := hfT _ ha
    rw [← h1 _ ha] at this
    apply this
    simp [T, haD]

theorem proof_exists_fresh_perm (B F D : Finset 𝔸) (h : Disjoint B F) :
    ∃ ρ : FinPerm 𝔸, (∀ a ∈ F, ρ a = a) ∧ Disjoint (B.map ρ.toEmbedding) D := by
  obtain ⟨ρ, h1, h2⟩ := proof_exists_fresh_swap B (D ∪ F)
  exact ⟨ρ, fun a ha => h1 a (fun hb => Finset.disjoint_left.1 h hb ha)
    fun hb => Finset.disjoint_left.1 h2 hb (Finset.mem_union_right _ ha),
    h2.mono_right Finset.subset_union_left⟩

end SSA.Nom
