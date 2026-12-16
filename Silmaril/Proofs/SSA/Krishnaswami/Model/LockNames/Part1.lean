module

public import Silmaril.SSA.Krishnaswami.Model.LockNames.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/LockNames.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.LockNames

open Nom SepAlg Heap

open GhostHeap

open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
theorem proof_smul_listSet (π : FinPerm 𝔸) (l : 𝔸) : π • listSet l = listSet (π l) := by
  ext p
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · rintro ⟨a, ha, e⟩
    exact ⟨π a, fun h => ha (π.injective h), by rw [← smul_cell2, ← e, smul_inv_smul]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨π⁻¹ a, fun h => ha (by rw [← h, FinPerm.apply_inv_self]),
      by rw [smul_cell2, FinPerm.inv_apply_self]⟩

end SSA.LockNames
