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

end SSA.Pool.RoundSides.Proofs
