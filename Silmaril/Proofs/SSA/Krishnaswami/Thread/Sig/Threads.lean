module

public import Silmaril.SSA.Krishnaswami.Thread.Sig.Threads.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Sig.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

section Sig

variable {𝔸 : Type u} [DecidableEq 𝔸]

theorem ThrSet.proof_one_smul (E : ThrSet 𝔸) : (1 : FinPerm 𝔸) • E = E := by
  obtain ⟨s⟩ := E
  change (⟨s.image ((1 : FinPerm 𝔸) • ·)⟩ : ThrSet 𝔸) = ⟨s⟩
  congr 1
  simp

theorem ThrSet.proof_mul_smul (π ρ : FinPerm 𝔸) (E : ThrSet 𝔸) :
    (π * ρ) • E = π • ρ • E := by
  obtain ⟨s⟩ := E
  change (⟨s.image ((π * ρ) • ·)⟩ : ThrSet 𝔸) = ⟨(s.image (ρ • ·)).image (π • ·)⟩
  congr 1
  rw [Finset.image_image]
  refine Finset.image_congr fun i _ => ?_
  exact mul_smul π ρ i

theorem ThrSet.proof_exists_supports (E : ThrSet 𝔸) :
    ∃ s : Finset 𝔸, ∀ π : FinPerm 𝔸, (∀ a ∈ (s : Set 𝔸), π a = a) → π • E = E := by
  refine ⟨E.names, fun π hπ => ?_⟩
  obtain ⟨s⟩ := E
  change (⟨s.image (π • ·)⟩ : ThrSet 𝔸) = ⟨s⟩
  congr 1
  have h : ∀ i ∈ s, π • i = i := by
    intro i hi
    cases i with
    | inl a =>
      change (Sum.inl (π a) : Thr 𝔸) = Sum.inl a
      rw [hπ a]
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨Sum.inl a, hi, Finset.mem_singleton_self a⟩)
    | inr u => rfl
  calc s.image (π • ·) = s.image id := Finset.image_congr fun i hi => h i (Finset.mem_coe.1 hi)
    _ = s := Finset.image_id

end Sig

end SSA
