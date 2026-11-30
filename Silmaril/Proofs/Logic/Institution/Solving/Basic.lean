module

public import Silmaril.Logic.Institution.Solving.Defs

public section

namespace Silmaril.Proofs.Logic.Institution.Solving

open Silmaril.Logic.Institution

universe w m₁ m₂

theorem entails_iff_unsatisfiable_insert {R : Room.{w, m₁, m₂}} {Γ : Set R.Sen}
    {φ negφ : R.Sen} (complement : ∀ M, R.Sat M negφ ↔ ¬ R.Sat M φ) :
    R.Entails Γ φ ↔ R.Unsatisfiable (insert negφ Γ) := by
  constructor
  · rintro entails ⟨M, holds⟩
    exact (complement M).mp (holds _ (Set.mem_insert _ _))
      (entails M fun ψ hψ => holds ψ (Set.mem_insert_of_mem _ hψ))
  · intro refutes M holds
    by_contra hφ
    refine refutes ⟨M, fun ψ hψ => ?_⟩
    rcases Set.mem_insert_iff.mp hψ with rfl | hψ
    · exact (complement M).mpr hφ
    · exact holds ψ hψ

end Silmaril.Proofs.Logic.Institution.Solving
