module

public import Silmaril.SSA.Krishnaswami.Nom.Restriction.Part2.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Nom/Restriction.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Nom

open Equiv

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X : Type*} [Nominal 𝔸 X]

namespace Res

theorem proof_resRel_smul (π : FinPerm 𝔸) {p q : Finset 𝔸 × X} (h : ResRel p q) :
    ResRel (p.1.map π.toEmbedding, π • p.2) (q.1.map π.toEmbedding, π • q.2) := by
  obtain ⟨ρ, h1, h2⟩ := h
  refine ⟨π * ρ * π⁻¹, by simp [mul_smul, h1], fun a ha => ?_⟩
  rw [mem_supp_smul] at ha
  obtain ⟨h3, h4⟩ := h2 _ ha
  have e : (π * ρ * π⁻¹) a = π (ρ (π⁻¹ a)) := rfl
  refine ⟨fun hna => ?_, ?_⟩
  · rw [e, h3 fun hb => hna (mem_map_perm.mpr hb)]
    simp
  · rw [e, mem_map_perm, mem_map_perm, h4]
    simp

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_map_one (B : Finset 𝔸) : B.map (1 : FinPerm 𝔸).toEmbedding = B := by
  ext a
  rw [mem_map_perm]
  exact Iff.rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_map_mul (π σ : FinPerm 𝔸) (B : Finset 𝔸) :
    B.map (π * σ).toEmbedding = (B.map σ.toEmbedding).map π.toEmbedding := by
  ext a
  rw [mem_map_perm, mem_map_perm, mem_map_perm]
  exact Iff.rfl

theorem proof_resRel_union (C : Finset 𝔸) :
    ∀ p q : Finset 𝔸 × X, ResRel p q → ResRel (C ∪ p.1, p.2) (C ∪ q.1, q.2) := by
  rintro ⟨B, x⟩ ⟨B', x'⟩ ⟨π, h1, h2⟩
  refine ⟨π, h1, fun a ha => ?_⟩
  obtain ⟨h3, h4⟩ := h2 a ha
  simp only [Finset.mem_union, not_or] at h3 h4 ⊢
  refine ⟨fun hn => h3 hn.2, ?_, ?_⟩
  · rintro (hc | hb)
    · by_cases hb : a ∈ B
      · exact Or.inr (h4.1 hb)
      · rw [h3 hb]; exact Or.inl hc
    · exact Or.inr (h4.1 hb)
  · rintro (hc | hb)
    · by_cases hb : a ∈ B
      · exact Or.inr hb
      · rw [h3 hb] at hc; exact Or.inl hc
    · exact Or.inr (h4.2 hb)

end Res

end SSA.Nom
