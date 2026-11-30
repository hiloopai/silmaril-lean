module

import Silmaril.Logic.Institution.Solving.Nonhalting.Thms

namespace Silmaril.Logic.Institution.Solving.Nonhalting

open Nat.Partrec (Code)

-- The two evaluator equations are for composition and successor.
private theorem evalTwoSuccessors : Code.evaln 2 (.comp .succ .succ) 0 = some 2 := by
  simp [Code.evaln.eq_7, Code.evaln.eq_3]

-- Applying successor twice at zero yields a checked refutation of its nonhalting claim.
example : (match checkRefutation (.comp .succ .succ) ⟨2, 2⟩ with
  | some (.unsat _) => true
  | _ => false) = true := by
  simp [checkRefutation, Room.checkUnsat, SoundChecker.certify, checker, evalTwoSuccessors]

example : (refuteWithin (.comp .succ .succ) 2).isSome = true := by
  simp [refuteWithin_isSome_iff, evalTwoSuccessors]

-- Fuel one gives unknown because Mathlib's evaluator also bounds the intermediate input.
example : refuteWithin (.comp .succ .succ) 1 = none := by
  simp [refuteWithin, Code.evaln.eq_7, Code.evaln.eq_3]

-- Changing just the claimed output causes the checker to reject.
example : checkRefutation (.comp .succ .succ) ⟨2, 3⟩ = none := by
  simp [checkRefutation, Room.checkUnsat, SoundChecker.certify, checker, evalTwoSuccessors]

end Silmaril.Logic.Institution.Solving.Nonhalting
