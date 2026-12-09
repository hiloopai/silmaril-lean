module

import Silmaril.Wasm.Wax.Full.Conditions.GreedyBridge
meta import Silmaril.Wasm.Wax.Full.Conditions.GreedyBridge

namespace Silmaril.Wasm.Wax.Full.Conditions.GreedyBridgeTests

private def seen : Std.HashSet (List Bool) := Std.HashSet.insert (∅) []

private def boolInfo : VarInfo := { kind := .bool }
private def vars : Vars := [("a", boolInfo), ("b", boolInfo)]
private def condA : Cond := .var (.noLoc "a")
private def key : Nat → List Bool := fun k => outcomes vars [condA] (decode vars k)
private def seenFalse : Std.HashSet (List Bool) := Std.HashSet.insert (∅) [false]

example :
    explore [] [] 4 [0, 1] seen #[] = explore [] [] 4 [] seen #[] ∧
      greedyFrom (fun k => outcomes [] [] (decode [] k)) [[]] [0, 1] = ([[]], []) := by
  refine explore_greedy_constant_skip [] [] 4 [0, 1] [] seen [[]] #[] ?_ ?_ ?_
  · simp [seen]
  · simp
  · intro k hk
    rfl

#guard match explore [] [] 4 [0, 1] seen #[] with
  | .ok cs => cs == []
  | _ => false

#guard match greedyFrom (fun k => outcomes [] [] (decode [] k)) [[]] [0, 1] with
  | (seen', accepted) => seen' == [[]] && accepted == []

example : greedyFrom key [[false]] ([0, 2] ++ [1]) =
    ([[true], [false]], [1]) := by decide

example : greedyFrom key [[false]] [0, 2] = ([[false]], []) := by decide

example :
    explore vars [condA] 4 ([0, 2] ++ [1]) seenFalse #[] =
      explore vars [condA] 4 [1] seenFalse #[] := by
  refine explore_seen_constant_append vars [condA] 4 [0, 2] [1] [false] seenFalse #[] ?_ ?_
  · simp [seenFalse]
  · intro k hk
    simp only [List.mem_cons] at hk
    rcases hk with rfl | rfl | h
    · decide
    · decide
    · cases h

#guard match explore vars [condA] 4 ([0, 2] ++ [1]) seenFalse #[] with
  | .ok [ρ] => ρ == decode vars 1
  | _ => false

end Silmaril.Wasm.Wax.Full.Conditions.GreedyBridgeTests
