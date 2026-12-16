module

public import Silmaril.SSA.SameBaseConsequence.Separation
public import Silmaril.SSA.CalculusInstitution.KleisliImageTheory
public import Mathlib.Data.Set.Countable

/-! # Noncompactness with a satisfiable premise set -/

@[expose] public section

namespace Silmaril.SSA.SameBaseConsequence.Orbit

open _root_.SSA _root_.SSA.TypeModel Silmaril.SSA.CalculusInstitution
open Freyd.KleisliImage

universe u

/-- On the relational background the pure successor step passes every test. -/
def continuing : Categorical (Type u) signature :=
  ⟨rel, standard rel (Rel.pure fun a => Sum.inr ⟨a.down + 1⟩)⟩

theorem continuing_test (n : ℕ) : (categorical (Type u)).Sat continuing (test n) := by
  apply (sat_test continuing.interp n).mpr
  simp only [step_eval, advance, Interp.interpP, Interp.var_z]
  rfl

/-- The monadic consequence has a model, obtained from the powerset
representation of the continuing relation. -/
theorem monadic_satisfiable : ∃ M, M ∈ (monadic (Type u)).modelsOf premises :=
  ⟨realize continuing rel_representable.choose, fun _ ⟨n, hn⟩ =>
    hn ▸ (sat_realize (iter_invariant (Type u) .imp) continuing _ _).mpr (continuing_test n)⟩

theorem test_injective : Function.Injective test := fun i j he =>
  Classical.byContradiction fun ne =>
    (coordinate_test.{0} j j).mp (he ▸ (coordinate_test j i).mpr ne) rfl

theorem premises_countable : premises.Countable := Set.countable_range test

theorem premises_infinite : premises.Infinite := Set.infinite_range_of_injective test_injective

variable {Γ : Set (Sentence (direct .imp) signature)}

theorem coordinate_models (h : Γ ⊆ premises) {k : ℕ} (hk : test k ∉ Γ) :
    coordinate k ∈ (categorical (Type u)).modelsOf Γ := by
  intro q hq
  obtain ⟨n, rfl⟩ := h hq
  exact (coordinate_test k n).mpr (fun e => hk (e ▸ hq))

/-- Even a single omission gives a monadic countermodel. -/
theorem omitted_test (h : Γ ⊆ premises) {k : ℕ} (hk : test k ∉ Γ) :
    ¬ (monadic (Type u)).Entails Γ conclusion :=
  fun e => coordinate_fails k
    ((monadic_entails_iff (iter_invariant (Type u) .imp) Γ conclusion).mp e
      (coordinate k) rel_representable (coordinate_models h hk))

theorem monadic_subset_iff (h : Γ ⊆ premises) :
    (monadic (Type u)).Entails Γ conclusion ↔ Γ = premises :=
  ⟨fun e => Set.Subset.antisymm h (fun _ ⟨_, hn⟩ =>
    hn ▸ Classical.byContradiction fun hk => omitted_test h hk e), fun e => e.symm ▸ monadic_entails⟩

/-- Semantic consequence for this signature on Set is noncompact. -/
theorem no_finite_subset (h : Γ ⊆ premises) (hf : Γ.Finite) :
    ¬ (monadic (Type u)).Entails Γ conclusion :=
  fun e => premises_infinite ((monadic_subset_iff h).mp e ▸ hf)

end Silmaril.SSA.SameBaseConsequence.Orbit
