module

public import Silmaril.SSA.Krishnaswami.Nom.FinPerm.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Nom/FinPerm.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Nom

open Equiv

variable {𝔸 : Type*}

namespace FinPerm

theorem proof_map_eq_of_fixes {π : FinPerm 𝔸} {B : Finset 𝔸} (h : ∀ a ∈ B, π a = a) :
    B.map π.toEmbedding = B := by
  ext a
  rw [mem_map]
  constructor
  · intro ha
    have := h _ ha
    rw [apply_inv_self] at this
    rw [← this] at ha
    exact ha
  · intro ha
    rwa [inv_apply_of_fixes (h a ha)]

end FinPerm

end SSA.Nom
