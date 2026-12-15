module

public import Silmaril.SSA.Krishnaswami.Run.Compose.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ghost/Fam.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Fam

open Nom
open scoped Pointwise

variable {𝔸 : Type*} {A W : Type*} [MulAction (FinPerm 𝔸) A] [MulAction (FinPerm 𝔸) W]

theorem proof_action_fs (π : FinPerm 𝔸) (sat : A → Set W)
    (h : ∃ s : Finset 𝔸, FunSupports (↑s : Set 𝔸) sat) :
    ∃ s : Finset 𝔸, FunSupports (↑s : Set 𝔸) (fun a => π • sat (π⁻¹ • a)) := by
  classical
  obtain ⟨s, hs⟩ := h
  refine ⟨s.map π.toEmbedding, fun ρ hρ a => ?_⟩
  have hσ : ∀ b ∈ (↑s : Set 𝔸), (π⁻¹ * ρ * π) b = b := fun b hb => by
    have h1 : ρ (π b) = π b := hρ (π b) (by
      rw [Finset.mem_coe, FinPerm.mem_map, FinPerm.inv_apply_self]; exact hb)
    simp [h1]
  have := hs (π⁻¹ * ρ * π) hσ (π⁻¹ • a)
  show ρ • π • sat (π⁻¹ • a) = π • sat (π⁻¹ • ρ • a)
  have e : π⁻¹ • ρ • a = (π⁻¹ * ρ * π) • π⁻¹ • a := by simp [mul_smul]
  rw [e, ← this]
  simp [mul_smul]

end SSA.Fam
