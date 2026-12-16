module

public import Silmaril.SSA.HeapLocal.Frame.Thms

public section

namespace Silmaril.SSA.HeapLocal.Proofs

open _root_.SSA _root_.SSA.Nom
variable {A U : Type} [DecidableEq A] [Infinite A] [Nominal A U]

theorem global_supported (π : FinPerm A) (c : Global A U) :
    FsFun A (fun h => π • c.val (π⁻¹ • h)) := by
  obtain ⟨s, hs⟩ := c.property
  refine ⟨s.map π.toEmbedding, fun σ hσ w => ?_⟩
  have h : ∀ a ∈ s, (π⁻¹ * σ * π) a = a := by
    intro a ha
    change π⁻¹ (σ (π a)) = a
    rw [hσ (π a) (Finset.mem_map.mpr ⟨a, ha, rfl⟩)]
    exact π.toPerm.symm_apply_apply a
  have e := hs (π⁻¹ * σ * π) h (π⁻¹ • w)
  simpa [mul_smul] using congrArg (π • ·) e

end Silmaril.SSA.HeapLocal.Proofs
