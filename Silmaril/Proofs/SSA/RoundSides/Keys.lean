module

public import Silmaril.SSA.RoundSides.Keys.Defs

/-! Independent proofs about the domains of Krishnaswami's three token maps. -/

public section

namespace SSA.Pool.RoundSides.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]

variable {p q r : Part A W F}

theorem keys_join (j : Join p q r) : keys r = keys p ∪ keys q := by
  unfold keys
  rw [FMap.join_dom j.2.1, FMap.join_dom j.2.2.1, FMap.join_dom j.2.2.2]
  ac_rfl

omit [NomSepAlg A W] in
theorem keys_tokens (p : Part A W F) : keys p ⊆ supp (𝔸 := A) p.2 := by
  rcases p with ⟨h, f, g, k⟩
  change f.dom ∪ g.dom ∪ k.dom ⊆ supp (f, g, k)
  rw [supp_prod, supp_prod, Finset.union_assoc]
  exact Finset.union_subset_union (FMap.dom_subset_supp f)
    (Finset.union_subset_union (FMap.dom_subset_supp g) (FMap.dom_subset_supp k))

omit [Infinite A] in
private theorem map_keys (π : FinPerm A) (p : Part A W F) :
    keys (π • p) = (keys p).map π.toEmbedding := by
  change (π • p.2.1).dom ∪ (π • p.2.2.1).dom ∪ (π • p.2.2.2).dom = _
  simp [keys, Finset.map_union]

theorem named_of_fixed {sem : F → Set (Part A W F)} (fixed : FixedKeys sem)
    (equiv : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ)) : NamedKeys sem := by
  intro φ p hp a ha
  by_contra absent
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (keys p ∪ supp φ)
  rw [Finset.mem_union, not_or] at hb
  let π := FinPerm.swap a b
  have same : π • φ = φ := supp_supports φ π fun x hx =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => absent (e ▸ hx)) (fun e => hb.2 (e ▸ hx))
  have moved := equiv π φ p hp
  rw [same] at moved
  apply hb.1
  rw [fixed φ p (π • p) hp moved, map_keys]
  exact Finset.mem_map.mpr ⟨a, ha, FinPerm.swap_apply_left _ _⟩

end SSA.Pool.RoundSides.Proofs
