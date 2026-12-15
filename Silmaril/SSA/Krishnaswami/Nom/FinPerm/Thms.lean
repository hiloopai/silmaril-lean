module

public import Silmaril.SSA.Krishnaswami.Nom.FinPerm.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Nom.FinPerm

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Nom/FinPerm.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Nom

open Equiv

variable {𝔸 : Type*}

namespace FinPerm

/-- A permutation that fixes the names of a set fixes the set. -/
theorem map_eq_of_fixes {π : FinPerm 𝔸} {B : Finset 𝔸} (h : ∀ a ∈ B, π a = a) :
    B.map π.toEmbedding = B :=
  proof_map_eq_of_fixes h

/-- A permutation that fixes `G` leaves it in the image of every set that has it. -/
theorem subset_map_of_fixes {π : FinPerm 𝔸} {G D : Finset 𝔸} (hπ : ∀ a ∈ G, π a = a)
    (h : G ⊆ D) : G ⊆ D.map π.toEmbedding := fun a ha => by
  rw [mem_map, inv_apply_of_fixes (hπ a ha)]
  exact h ha

variable [DecidableEq 𝔸]

@[simp] theorem swap_apply_left (a b : 𝔸) : swap a b a = b := Equiv.swap_apply_left a b

@[simp] theorem swap_apply_right (a b : 𝔸) : swap a b b = a := Equiv.swap_apply_right a b

theorem swap_apply_of_ne_of_ne {a b c : 𝔸} (h1 : c ≠ a) (h2 : c ≠ b) : swap a b c = c :=
  Equiv.swap_apply_of_ne_of_ne h1 h2

@[simp] theorem swap_inv (a b : 𝔸) : (swap a b)⁻¹ = swap a b :=
  Subtype.ext (Equiv.swap_inv a b)

end FinPerm

end SSA.Nom
