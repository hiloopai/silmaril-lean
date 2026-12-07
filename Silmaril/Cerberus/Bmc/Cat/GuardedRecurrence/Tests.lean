module

import Silmaril.Cerberus.Bmc.Cat.GuardedRecurrence.Thms

namespace Silmaril.Cerberus.Bmc.Cat

private def active : Fin 3 → Bool := fun i => i != 1
private def step : Matrix 3 := fun i j =>
  (i == 0 && j == 2) || (i == 0 && j == 1) || (i == 1 && j == 0)
private def solution : Matrix 3 := fun i j =>
  !active i || !active j || (i == 0 && j == 2)

-- An inactive raw back edge and true inactive recursive cells do not leak.
private theorem stepRank : step.checkStrictRank active id = true := by decide
private theorem solutionEq : solution.GuardedRecurrence step active := by
  unfold Matrix.GuardedRecurrence Matrix.GuardedColumn Matrix.Holds
  decide

example : solution.Holds 0 2 ↔ (step.guard active).plus.Holds 0 2 :=
  Matrix.guardedRecurrence_iff_plus solutionEq stepRank 0 2 (by decide) (by decide)

example : step.checkStrictRank (fun _ => true) id = false := by decide

-- A rank is not enough when an active equation row is missing. Here the
-- unconstrained H(1,2) bit propagates to H(0,2), although 2 is unreachable.
private def shortStep : Matrix 3 := fun i j => i == 0 && j == 1
private def badSolution : Matrix 3 := fun i j => shortStep i j || (i != 2 && j == 2)

example : shortStep.checkStrictRank (fun _ => true) id = true := by decide

example : ∀ a b : Fin 3, a ≠ 1 → (badSolution a b = true ↔
    shortStep a b = true ∨ ∃ k, shortStep a k = true ∧ badSolution k b = true) := by decide

example : badSolution 0 2 = true ∧ shortStep.plus 0 2 = false := by decide

end Silmaril.Cerberus.Bmc.Cat
