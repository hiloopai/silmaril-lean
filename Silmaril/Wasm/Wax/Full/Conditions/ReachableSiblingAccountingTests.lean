module

import Silmaril.Wasm.Wax.Full.Conditions.FixedOutcomeAccounting
meta import Silmaril.Wasm.Wax.Full.Conditions.FixedOutcomeAccounting

namespace Silmaril.Wasm.Wax.Full.Conditions.ReachableSiblingAccountingTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

private def boolInfo : VarInfo := { kind := .bool }
private def vars : Vars := [("a", boolInfo), ("b", boolInfo)]
private def condA : Cond := .var (.noLoc "a")
private def seenBoth : Std.HashSet (List Bool) :=
  Std.HashSet.insert (Std.HashSet.insert {} [true]) [false]
private def configFalse : Config := [("a", .bool false), ("b", .bool false)]
private def configTrue : Config := [("a", .bool true), ("b", .bool false)]
private def outFirstB : Array Config := #[configFalse, configTrue]
private def afterFirstB : SearchState :=
  { seen := seenBoth, out := outFirstB, leaves := 2 }

-- The actual production traversal reaches this state after the b=false child.
#guard match visit vars [condA] 10 10 [("a", boolInfo)]
    [("b", .bool false)] { seen := {}, out := #[], leaves := 0 } with
  | .ok st => st.leaves == 2 && st.out.toList == [configFalse, configTrue] &&
      st.seen.contains [false] && st.seen.contains [true]
  | _ => false

private theorem child_fixed_seen :
    ∀ r ∈ [Region.bool false, Region.bool true],
      ∃ v, fixedOutcomes [condA] [("a", r), ("b", .bool true)] = some v ∧
        afterFirstB.seen.contains [if r == .bool true then true else false] = true := by
  intro r hr
  have hr' : r = .bool false ∨ r = .bool true := by simpa using hr
  rcases hr' with rfl | rfl <;>
    simp [fixedOutcomes, condA, afterFirstB, seenBoth, evalPartial,
      Partial.isKnown, Partial.value!, Located.noLoc]

-- The reachable second b region fits exactly after the first child state.
example :
    visit.visitRegions vars [condA] 10 4 "a" []
      [Region.bool false, Region.bool true] [("b", .bool true)] afterFirstB =
      .ok { afterFirstB with leaves := 4 } := by
  apply visitRegions_fixed_seen_nonempty
  · intro r hr
    obtain ⟨v, hv, hs⟩ := child_fixed_seen r hr
    have heval : eval vars (fillFirst [] [("a", r), ("b", .bool true)]) condA =
        (if (r == .bool true) = true then true else false) := by
      have hr' : r = .bool false ∨ r = .bool true := by simpa using hr
      rcases hr' with (rfl | rfl) <;>
        simp [vars, condA, eval, fillFirst, Located.noLoc]
    have hmap : List.map (eval vars (fillFirst [] [("a", r), ("b", .bool true)])) [condA] =
        [if (r == .bool true) = true then true else false] := by simp [heval]
    rw [hmap]
    exact ⟨v, hv, hs⟩
  · decide

-- One less budget reports the first overflow after the first child succeeds.
example :
    visit.visitRegions vars [condA] 10 3 "a" []
      [Region.bool false, Region.bool true] [("b", .bool true)] afterFirstB =
      .error (.budget 4) := by
  apply visitRegions_fixed_seen_nonempty
  · intro r hr
    obtain ⟨v, hv, hs⟩ := child_fixed_seen r hr
    have heval : eval vars (fillFirst [] [("a", r), ("b", .bool true)]) condA =
        (if (r == .bool true) = true then true else false) := by
      have hr' : r = .bool false ∨ r = .bool true := by simpa using hr
      rcases hr' with (rfl | rfl) <;>
        simp [vars, condA, eval, fillFirst, Located.noLoc]
    have hmap : List.map (eval vars (fillFirst [] [("a", r), ("b", .bool true)])) [condA] =
        [if (r == .bool true) = true then true else false] := by simp [heval]
    rw [hmap]
    exact ⟨v, hv, hs⟩
  · decide

end Silmaril.Wasm.Wax.Full.Conditions.ReachableSiblingAccountingTests
