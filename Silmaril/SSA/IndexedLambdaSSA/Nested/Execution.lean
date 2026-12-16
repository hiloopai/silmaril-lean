module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Operational

/-! # Infinite small-step executions of the native resumption machine -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Nested

open Silmaril.Isotope LambdaSSA.Resumption

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w}

/-- One infinite execution, including every administrative step. An
unanswered request by itself does not supply infinitely many steps. -/
def Forever (I : Φ → Value α → σ → Value α → σ → Prop) (a : Control α Φ) (s : σ) : Prop :=
  ∃ (c : Nat → Control α Φ) (state : Nat → σ), c 0 = a ∧ state 0 = s ∧
    ∀ i, Step I (c i) (state i) (c (i + 1)) (state (i + 1))

end Silmaril.SSA.IndexedLambdaSSA.Nested
