module

public import Silmaril.Logic.Smt.NelsonOppen.StableInfinite.Defs
import Silmaril.Proofs.Logic.Smt.NelsonOppen.StableInfinite.Translation
import Silmaril.Proofs.Logic.Smt.NelsonOppen.StableInfinite.Normalize

public section

namespace Silmaril.Logic.Smt.NelsonOppen.StableInfinite

open Silmaril.Logic.Institution.Examples

variable {Sg : FOL.Signature}

/-- Translation preserves and reflects FOL satisfaction under the transported valuation. -/
theorem realize_translate (M : FOL.Structure Sg) {A : Type} (e : ∀ s, M.carrier s ≃ A)
    {k : ℕ} {Γ : Fin k → Sg.S} (φ : FOL.Formula Sg Γ) (ρ : ∀ i, M.carrier (Γ i)) :
    letI := toMathlib M e
    (translate φ).Realize Empty.elim ((fun i => e (Γ i) (ρ i)) ∘ Fin.rev) ↔ φ.Holds M ρ :=
  Proofs.Logic.Smt.NelsonOppen.StableInfinite.realize_translate M e φ ρ

/-- An infinite model of a countable single-sorted signature has a model on `ℕ` that embeds
elementarily into the original model and contains all the values of the given valuation.
Elementarity here is stated directly for every FOL formula, including closed sentences. -/
theorem normalize [Subsingleton Sg.S] [Countable (language Sg).Symbols]
    (s : Sg.S) (M : FOL.Structure Sg) [Infinite (M.carrier s)]
    {k : ℕ} {Γ : Fin k → Sg.S} (ρ : ∀ i, M.carrier (Γ i)) :
    ∃ (N : FOL.Structure Sg) (e : ∀ t, N.carrier t ↪ M.carrier t)
      (ρ' : ∀ i, N.carrier (Γ i)),
      (∀ t, N.carrier t = ℕ) ∧ (∀ i, e (Γ i) (ρ' i) = ρ i) ∧
      (∀ {l : ℕ} {Ξ : Fin l → Sg.S} (φ : FOL.Formula Sg Ξ) (v : ∀ i, N.carrier (Ξ i)),
        φ.Holds N v ↔ φ.Holds M (fun i => e (Ξ i) (v i))) :=
  Proofs.Logic.Smt.NelsonOppen.StableInfinite.normalize s M ρ

/-- Classical stable infiniteness supplies a common countably infinite carrier by downward
Löwenheim–Skolem, retaining the valuation of the chosen infinite model. -/
theorem natModelProperty_of_stablyInfinite [Subsingleton Sg.S] [Countable (language Sg).Symbols]
    {s : Sg.S} {T : Set (FOL.Sentence Sg)} (h : StablyInfinite s T) : NatModelProperty s T :=
  Proofs.Logic.Smt.NelsonOppen.StableInfinite.natModelProperty_of_stablyInfinite h

/-- A model on `ℕ` is an infinite model. -/
theorem stablyInfinite_of_natModelProperty {s : Sg.S} {T : Set (FOL.Sentence Sg)}
    (h : NatModelProperty s T) : StablyInfinite s T := by
  intro k Γ Δ hq hsat
  obtain ⟨N, ρ, hNat, hN⟩ := h Δ hq hsat
  exact ⟨N, ρ, (hNat s).symm ▸ inferInstanceAs (Infinite ℕ), hN⟩

end Silmaril.Logic.Smt.NelsonOppen.StableInfinite
