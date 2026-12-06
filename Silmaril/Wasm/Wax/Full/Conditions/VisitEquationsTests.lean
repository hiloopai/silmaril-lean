module

import Silmaril.Wasm.Wax.Full.Conditions.VisitEquations
meta import Silmaril.Wasm.Wax.Full.Conditions.VisitEquations

namespace Silmaril.Wasm.Wax.Full.Conditions.VisitEquationsTests

private def boolInfo : VarInfo := { kind := .bool }
private def vars : Vars := [("a", boolInfo)]
private def fixedCond : Cond := .and []
private def openCond : Cond := .var (.noLoc "a")
private def initial : SearchState := { seen := {}, out := #[], leaves := 0 }
private def seenFalse : SearchState :=
  { seen := Std.HashSet.insert {} [false], out := #[], leaves := 0 }
private def falseConfig : Config := [("a", .bool false)]

-- `remember` checks seen before output size and leaves the state unchanged.
example : remember vars [openCond] 0 falseConfig seenFalse = .ok seenFalse := by
  simp [remember, vars, openCond, falseConfig, seenFalse, eval, boolInfo,
    Located.noLoc]

-- An unseen representative is pushed before the cap check reports its size.
example : remember vars [openCond] 0 falseConfig initial = .error (.cap 1) := by
  simp [remember, vars, openCond, falseConfig, initial, eval, boolInfo,
    Located.noLoc]

-- A known root outcome takes the fill/leaf-budget/remember branch before regions.
example : fixedOutcomes [fixedCond] [] = some [true] := by decide

example :
    visit vars [fixedCond] 1 1 vars [] initial =
      match fixedOutcomes [fixedCond] [] with
      | some _ =>
        let ρ := fillFirst vars []
        let leaves := initial.leaves + 1
        if leaves > 1 then .error (.budget leaves)
        else remember vars [fixedCond] 1 ρ { initial with leaves }
      | none => visit.visitRegions vars [fixedCond] 1 1 "a" [] (regions boolInfo) [] initial := by
  exact visit_cons_equation vars [fixedCond] 1 1 "a" boolInfo [] [] initial

-- An unassigned variable stays unknown at the root and delegates to region selection.
example : fixedOutcomes [openCond] [] = none := by decide

example :
    visit vars [openCond] 1 1 vars [] initial =
      visit.visitRegions vars [openCond] 1 1 "a" [] (regions boolInfo) [] initial := by
  have h := visit_cons_equation vars [openCond] 1 1 "a" boolInfo [] [] initial
  change visit vars [openCond] 1 1 [("a", boolInfo)] [] initial = _
  rw [h]
  have hnone : fixedOutcomes [openCond] [] = none := by decide
  rw [hnone]

-- The first region call preserves the production error-first and tail order.
example (r : Region) (rs : List Region) :
    visit.visitRegions vars [openCond] 1 1 "a" [] (r :: rs) [] initial =
      match visit vars [openCond] 1 1 [] [("a", r)] initial with
      | .error e => .error e
      | .ok st' => visit.visitRegions vars [openCond] 1 1 "a" [] rs [] st' := by
  exact visitRegions_cons_equation vars [openCond] 1 1 "a" [] r rs [] initial

end Silmaril.Wasm.Wax.Full.Conditions.VisitEquationsTests
