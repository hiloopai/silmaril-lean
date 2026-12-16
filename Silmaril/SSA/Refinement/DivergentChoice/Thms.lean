module

public import Silmaril.SSA.Refinement.DivergentChoice.Defs
import Silmaril.Proofs.SSA.Refinement.DivergentChoice

/-!
# Choice before divergence on Neel Krishnaswami's standard SC heap

Concurrent refinement §4.5(ii) compares two possible releases before
divergence. Neither branch returns a heap.
-/

public section

namespace SSA.Refinement.DivergentChoice

open Designated.SC.Std Nom

variable {A : Type} [DecidableEq A] [Infinite A] {a b : A} {D : Finset A} {w : Heap A}

/-- The two addresses suffice to support the entire base tree. -/
theorem supports (ha : a ∈ D) (hb : b ∈ D) : Supports (↑D : Set A) (eitherCell a b) :=
  Proofs.supports ha hb

/-- The standard machine never faults, can diverge and has no finite exit. -/
theorem outcomes (ha : a ∈ w.dom) (hb : b ∈ w.dom) :
    ¬ (model A).Mt.Faults (eitherCell a b) w ∧ (model A).Mt.Diverges (eitherCell a b) w ∧
      ∀ o, ¬ (model A).Mt.ExitsTo (eitherCell a b) w o :=
  Proofs.outcomes ha hb

end SSA.Refinement.DivergentChoice
