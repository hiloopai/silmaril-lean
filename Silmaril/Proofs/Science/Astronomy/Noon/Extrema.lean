module

public import Silmaril.Science.Astronomy.Noon.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Finset

namespace Silmaril.Proofs.Science.Astronomy.Noon

open Silmaril.Science.Astronomy.Noon

public theorem bddAbove_magnitudes {ι : Type*} {support : Set ι} {difference : ι → ℝ} {bound : ℝ}
    (h : ∀ c ∈ support, |difference c| ≤ bound) : BddAbove (magnitudes support difference) := by
  refine ⟨bound, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact h c hc

public theorem greatest_of_witness {ι : Type*} {support : Set ι} {difference : ι → ℝ} {bound : ℝ}
    (h : ∀ c ∈ support, |difference c| ≤ bound)
    (witness : ∃ c ∈ support, |difference c| = bound) :
    IsGreatest (magnitudes support difference) bound := by
  refine ⟨witness, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact h c hc

public theorem greatest_of_finite {ι : Type*} {support : Set ι} {difference : ι → ℝ}
    (hn : support.Nonempty) (hf : support.Finite) :
    IsGreatest (magnitudes support difference) (sSup (magnitudes support difference)) :=
  (hn.image _).isGreatest_csSup (hf.image _)

end Silmaril.Proofs.Science.Astronomy.Noon
