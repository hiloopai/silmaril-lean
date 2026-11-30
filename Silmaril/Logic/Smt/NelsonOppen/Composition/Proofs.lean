module

public import Silmaril.Logic.Smt.NelsonOppen.Composition.Defs
import Silmaril.Logic.Smt.NelsonOppen.Glue

public section

namespace Silmaril.Logic.Smt.NelsonOppen.CompositionProofs

open Silmaril.Logic.Institution.Examples

variable {S : Type} {L R : Language S} {k : Nat} {Γ : Fin k → S}
  {T : Set (FOL.Sentence L.toFOL)} {U : Set (FOL.Sentence R.toFOL)}
  {Φ : List (FOL.Formula L.toFOL Γ)} {Ψ : List (FOL.Formula R.toFOL Γ)}

theorem equicardinalSat_of_combinedSat (h : CombinedSat T U Γ Φ Ψ) :
    EquicardinalSat T U Γ Φ Ψ := by
  obtain ⟨P, ρ, hT, hΦ⟩ := h
  refine ⟨(FOL.Structure.reduct (L.inl R)).obj P, ρ,
    (FOL.Structure.reduct (L.inr R)).obj P, ρ, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨fun _ => Equiv.refl _⟩, fun _ _ _ => Iff.rfl⟩
  · intro φ hφ
    exact (FOL.Sentence.holds_map (L.inl R) P φ).1 (hT _ (Or.inl ⟨φ, hφ, rfl⟩))
  · intro φ hφ
    exact (FOL.Formula.holds_map (L.inl R) P φ ρ).1
      (hΦ _ (List.mem_append_left _ (List.mem_map_of_mem hφ)))
  · intro ψ hψ
    exact (FOL.Sentence.holds_map (L.inr R) P ψ).1 (hT _ (Or.inr ⟨ψ, hψ, rfl⟩))
  · intro ψ hψ
    exact (FOL.Formula.holds_map (L.inr R) P ψ ρ).1
      (hΦ _ (List.mem_append_right _ (List.mem_map_of_mem hψ)))

theorem combinedSat_of_equicardinalSat (h : EquicardinalSat T U Γ Φ Ψ) :
    CombinedSat T U Γ Φ Ψ := by
  obtain ⟨M, ρ, N, τ, hM, hN, ⟨e⟩, pattern⟩ := h
  obtain ⟨f, hf⟩ := exists_equiv_align e τ ρ (fun i j h => (pattern i j h).symm)
  refine ⟨glue M N f, ρ, (models_glue_iff M N f T U).2 ⟨hM.1, hN.1⟩, ?_⟩
  intro φ hφ
  rcases List.mem_append.mp hφ with hLeft | hRight
  · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hLeft
    exact (formula_holds_glue_inl M N f ψ ρ).2 (hM.2 ψ hψ)
  · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hRight
    rw [← funext hf]
    exact (formula_holds_glue_inr M N f ψ τ).2 (hN.2 ψ hψ)

end Silmaril.Logic.Smt.NelsonOppen.CompositionProofs
