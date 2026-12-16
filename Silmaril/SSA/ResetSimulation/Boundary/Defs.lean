module

public import Silmaril.SSA.ExecutionComparison.Choice.Thms
public import Silmaril.SSA.Krishnaswami.Seg.Trees.Thms

/-!
# An idempotent map that loses divergence

New one-carrier version of Neel Krishnaswami's theory §3.12 counterexample.
The map changes the loop argument, so this tests an abstract generalization
of M9. It cannot be the entry map of precise havoc.
-/

@[expose] public noncomputable section

namespace SSA.ResetSimulation.Boundary

open ExecutionComparison.Choice

abbrev State := Unit ⊕ Count

/-- Preserve ordinary exits and include the recursive state in the common carrier. -/
def liftExit {X : Type} (f : X → State) : Unit ⊕ X → Tree S.R (Unit ⊕ State) :=
  Sum.elim (fun x => Tree.ret (.inl x)) fun y => Tree.ret (.inr (f y))

/-- The coin can loop forever on the left. The right summand counts down. -/
def step : State → Tree S.R (Unit ⊕ State)
  | .inl u => (coin u).bind (liftExit .inl)
  | .inr n => (down n).bind (liftExit .inr)

/-- Move to an arbitrary finite countdown. Leave every finite countdown alone. -/
def reset : State → Tree S.R State
  | .inl u => (choose u).bind (fun n => Tree.ret (.inr n))
  | .inr n => Tree.ret (.inr n)

/-- Reset only on recursive exits, exactly as in the semantic M9 premise. -/
def modified (x : State) : Tree S.R (Unit ⊕ State) :=
  (step x).bind (Machine.hat reset)

end SSA.ResetSimulation.Boundary
