module

import Silmaril.Wasm.Wax.Full.Conditions.FixedOutcomeAccounting
meta import Silmaril.Wasm.Wax.Full.Conditions.FixedOutcomeAccounting

namespace Silmaril.Wasm.Wax.Full.Conditions.FixedOutcomeAccountingTests

private def boolInfo : VarInfo := { kind := .bool }
private def vars : Vars := [("a", boolInfo)]
private def fixedCond : Cond := .and []
private def falseConfig : Config := [("a", .bool false)]
private def seenFixed : SearchState :=
  { seen := Std.HashSet.insert {} [true], out := #[], leaves := 0 }

-- The known outcome is a duplicate, but budget is checked before `remember`.
example :
    visit vars [fixedCond] 0 0 vars [] seenFixed = .error (.budget 1) := by
  apply visit_fixed_budget_error_cons (v := [true])
  · decide
  · decide

-- When one leaf fits, the duplicate retains seen/out and increments leaves.
example :
    visit vars [fixedCond] 1 1 vars [] seenFixed =
      .ok { seen := seenFixed.seen, out := #[], leaves := 1 } := by
  apply visit_fixed_seen_cons (v := [true])
  · decide
  · simp [vars, fixedCond, seenFixed, eval, evalAll, boolInfo]
  · decide

end Silmaril.Wasm.Wax.Full.Conditions.FixedOutcomeAccountingTests
