module

public import Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Examples.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Sets.Iteration.Examples

/-! # Sharp bounds, divergence and saturation -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Examples

theorem advance_prefix (i : Nat) : advance (Set.Iio i) = Set.Iio (i+1) :=
  Proofs.advance_prefix i

theorem stages (i : Nat) : bounded advance i ∅ = Set.Iio i :=
  Proofs.stages i

theorem growing : unbounded advance ∅ = Part.none ∧ least advance ∅ = Set.univ :=
  Proofs.growing

theorem advance_finite (s : Set Nat) (h : s.Finite) : (advance s).Finite := (h.image _).insert _

theorem capped_stages (k i : Nat) (hi : i ≤ k) : bounded (capped k) i ∅ = Set.Iio i :=
  Proofs.capped_stages k i hi

/-- Exactly k steps and k newly added elements, for every k. -/
theorem sharp (k : Nat) :
    (least (capped k) ∅).ncard = k ∧
    ∀ i, bounded (capped k) i ∅ = least (capped k) ∅ ↔ k ≤ i :=
  Proofs.sharp k

theorem seed_survives : {true} ∈ unbounded erase {true} ∧ erase {true} ≠ {true} :=
  ⟨(returns _ _ _).mpr ⟨⟨0, rfl⟩, Set.empty_subset _⟩, by change (∅ : Set Bool) ≠ {true}; simp⟩

theorem nonleast :
    {false} ∈ unbounded jump ∅ ∧ jump {true} ⊆ {true} ∧ ¬ ({false} : Set Bool) ⊆ {true} := by
  refine ⟨(returns _ _ _).mpr ⟨⟨1, ?_⟩, by simp [jump]⟩, by simp [jump]⟩
  simp [bounded, step, jump]

theorem negation :
    let t : Set Int := {-3,-2,-1,1,2,3}
    bounded reflect 1 {1,2,3} = t ∧ bounded reflect 2 {1,2,3} = t ∧
    t ∈ unbounded reflect {1,2,3} :=
  Proofs.negation

theorem mod_five :
    let t : Set Nat := {1,2,3,4}
    (∀ j, bounded twice (3+j) {1} = t) ∧ t ∈ unbounded twice {1} :=
  Proofs.mod_five

end Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Examples
