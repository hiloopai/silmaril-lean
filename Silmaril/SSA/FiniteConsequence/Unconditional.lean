module

public import Silmaril.SSA.FiniteConsequence.Separation
import Silmaril.Proofs.SSA.FiniteConsequence.Unconditional

/-! # The unguarded version of this rewrite fails in both classes -/

public section

namespace Silmaril.SSA.FiniteConsequence.Freeze

open Silmaril.SSA.SameBaseConsequence.Orbit Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

universe u

/-- The ordinary relational step that exits only at state one
distinguishes the programs by their finite returning runs. -/
theorem coordinate_refutes : ¬ (categorical (Type u)).Sat (coordinate 1) rewrite :=
  Silmaril.Proofs.SSA.FiniteConsequence.coordinate_refutes

theorem monadic_not_valid : ¬ (monadic (Type u)).Entails ∅ rewrite :=
  fun e => coordinate_refutes ((monadic_entails_iff (iter_invariant (Type u) .imp) ∅ rewrite).mp e
    (coordinate 1) rel_representable (fun _ h => h.elim))

theorem categorical_not_valid : ¬ (categorical (Type u)).Entails ∅ rewrite :=
  fun e => coordinate_refutes (e (coordinate 1) (fun _ h => h.elim))

end Silmaril.SSA.FiniteConsequence.Freeze
