module

import Silmaril.Wasm.Wax.Full.Conditions.VisitFirstChild
meta import Silmaril.Wasm.Wax.Full.Conditions.VisitFirstChild

namespace Silmaril.Wasm.Wax.Full.Conditions.VisitFirstChildTests

private def boolInfo : VarInfo := { kind := .bool }
private def pre : Vars := [("a", boolInfo)]
private def appended : String × VarInfo := ("b", boolInfo)
private def fixedCond : Cond := .and []
private def openCond : Cond := .var (.noLoc "b")
private def initial : SearchState := { seen := {}, out := #[], leaves := 0 }

-- A fixed root outcome stops at `remember` before any region child is selected.
example : fixedOutcomes [fixedCond] [] = some [true] := by decide

example :
    visit (pre ++ [appended]) [fixedCond] 1 1 (pre ++ [appended]).reverse [] initial =
      if initial.leaves + 1 > 1 then .error (.budget (initial.leaves + 1))
      else remember (pre ++ [appended]) [fixedCond] 1
        (fillFirst (pre ++ [appended]).reverse [])
        { initial with leaves := initial.leaves + 1 } := by
  apply visit_fixed_cons_stops (v := [true])
  decide

-- With an unknown root and an explicit first region, the child error is
-- returned directly. Only a successful child reaches the siblings, which keep
-- the original parent configuration `[]`.
example :
    visit (pre ++ [appended]) [openCond] 1 1
        (pre ++ [appended]).reverse [] initial =
      match visit (pre ++ [appended]) [openCond] 1 1 pre.reverse
          [("b", .bool false)] initial with
      | .error e => .error e
      | .ok st' =>
        visit.visitRegions (pre ++ [appended]) [openCond] 1 1 "b"
          pre.reverse [Region.bool true] [] st' := by
  apply visit_unknown_root_first_child pre appended [openCond] 1 1 [] initial
    (Region.bool false) [Region.bool true]
  · decide
  · rfl

end Silmaril.Wasm.Wax.Full.Conditions.VisitFirstChildTests
