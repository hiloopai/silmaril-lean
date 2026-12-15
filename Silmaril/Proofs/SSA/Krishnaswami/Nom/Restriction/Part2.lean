module

public import Silmaril.SSA.Krishnaswami.Nom.Restriction.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Nom/Restriction.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Nom

open Equiv

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X : Type*} [Nominal 𝔸 X]

namespace ResRel

theorem proof_symm {p q : Finset 𝔸 × X} (h : ResRel p q) : ResRel q p := by
  obtain ⟨π, h1, h2⟩ := h
  refine ⟨π⁻¹, by rw [← h1, inv_smul_smul], fun a ha => ?_⟩
  rw [← h1, mem_supp_smul] at ha
  obtain ⟨h3, h4⟩ := h2 _ ha
  have e : π (π⁻¹ a) = a := by simp
  rw [e] at h4
  refine ⟨fun hna => ?_, h4.symm⟩
  have h5 := h3 fun hb => hna (h4.mp hb)
  rw [e] at h5
  exact h5.symm

theorem proof_trans {p q r : Finset 𝔸 × X} (h : ResRel p q) (h' : ResRel q r) : ResRel p r := by
  obtain ⟨π, h1, h2⟩ := h
  obtain ⟨σ, h1', h2'⟩ := h'
  refine ⟨σ * π, by rw [mul_smul, h1, h1'], fun a ha => ?_⟩
  obtain ⟨f1, f2⟩ := h2 a ha
  have hπa : π a ∈ supp q.2 := by
    rw [← h1, mem_supp_smul]
    simpa using ha
  obtain ⟨g1, g2⟩ := h2' _ hπa
  refine ⟨fun hna => ?_, f2.trans g2⟩
  rw [FinPerm.mul_apply, g1 fun h => hna (f2.mpr h), f1 hna]

end ResRel

end SSA.Nom
