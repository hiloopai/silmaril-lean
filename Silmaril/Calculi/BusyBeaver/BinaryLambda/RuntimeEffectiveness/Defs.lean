module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Defs

/-! # Bounded leftmost halting on binary lambda words -/

@[expose] public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda

/-- The entire word decodes to a closed term whose full β-normal form is reached
in at most `budget` leftmost-outermost β-contractions. Malformed and open words
are rejected at every budget. -/
def HaltsWithin (word : List Bool) (budget : Nat) : Prop :=
  ∃ term steps result, decode word = some term ∧ steps ≤ budget ∧ HaltsIn term steps result

end Silmaril.Calculi.BusyBeaver.BinaryLambda
