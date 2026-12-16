module

public import Silmaril.SSA.AssertionSigma.Reachability.Thms
import Silmaril.Proofs.SSA.AssertionSigma.Rules

/-! # Semantic relative completeness of the two loop rules -/

public section

namespace Silmaril.SSA.AssertionSigma

universe u

variable {X Y : Type u} {f : X → Set (Y ⊕ X)} {Q : Set Y} {P : Set X}
variable {A : Tests X} {B : Tests Y}

/-- Liberal validity has a closed invariant whenever failure is observable. -/
theorem liberal_iff_invariant (hr : Observable A B (runs f)) (q : Qᶜ ∈ B) :
    P ⊆ liberal (runs f) Q ↔ ∃ I : Set X, Iᶜ ∈ A ∧ P ⊆ I ∧ I ⊆ liberal f (exits Q I) :=
  Proofs.liberal_iff_invariant hr q

/-- May validity admits an open invariant and a natural-number variant.
The rank is semantic. It need not be computable or definable in an assertion language. -/
theorem may_iff_variant (hr : Observable A B (runs f)) (q : Q ∈ B) :
    P ⊆ may (runs f) Q ↔ ∃ I ∈ A, ∃ d : X → ℕ, P ⊆ I ∧
      ∀ x ∈ I, x ∈ may f (exits Q {z | z ∈ I ∧ d z < d x}) :=
  Proofs.may_iff_variant hr q

/-- Invariance without descent, even for a deterministic total body,
does not establish termination of the loop. -/
theorem invariant_without_exit :
    ∃ f : Unit → Set (Unit ⊕ Unit),
      (∀ x, ∃ y, f x = {y}) ∧ Set.univ ⊆ liberal f (exits Set.univ Set.univ) ∧
        may (runs f) Set.univ = ∅ :=
  Proofs.invariant_without_exit

end Silmaril.SSA.AssertionSigma
