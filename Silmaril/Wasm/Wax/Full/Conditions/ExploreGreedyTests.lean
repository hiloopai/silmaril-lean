module

import Silmaril.Wasm.Wax.Full.Conditions.ExploreGreedy
meta import Silmaril.Wasm.Wax.Full.Conditions.ExploreGreedy

namespace Silmaril.Wasm.Wax.Full.Conditions.ExploreGreedyTests

/- The direct guards below exercise production order and the greedy result. The
theorem-level success statement remains compositional because its suffix proof
is supplied by a caller. -/

private def boolInfo : VarInfo := { kind := .bool }
private def vars : Vars := [("a", boolInfo), ("b", boolInfo)]
private def condA : Cond := .var (.noLoc "a")
private def key : Nat → List Bool := fun k => outcomes vars [condA] (decode vars k)
private def emptySeen : Std.HashSet (List Bool) := ∅

example : SeenExt emptySeen [] := by
  intro v
  simp [emptySeen]

example : SeenExt (Std.HashSet.insert emptySeen [false]) [[false]] := by
  apply seenExt_insert
  intro v
  simp [emptySeen]

example : greedyFrom key [] [0, 1] = ([[true], [false]], [0, 1]) := by
  decide

example : finish 1 #[] [decode vars 0, decode vars 1] =
    .error (.cap 2) := by
  rw [finish_cons]
  rw [finish_cons]
  simp

example : finish 2 #[] [decode vars 0, decode vars 1] =
    .ok [decode vars 0, decode vars 1] := by
  rw [finish_cons]
  rw [finish_cons]
  rfl

example : explore vars [condA] 0 [0, 1] emptySeen #[] = .error (.cap 1) := by
  apply explore_step_overflow vars [condA] 0 0 [1] emptySeen #[] [false]
  · rfl
  · simp [emptySeen]
  · decide

#guard match explore vars [condA] 2 [0, 1] emptySeen #[] with
  | .ok [first, second] => first == decode vars 0 && second == decode vars 1
  | _ => false

#guard match explore vars [condA] 0 [0, 1] emptySeen #[] with
  | .error (.cap n) => n == 1
  | _ => false

example : explore vars [condA] 0 [0, 2] (Std.HashSet.insert emptySeen [false]) #[decode vars 7] =
    exploreSpec vars [condA] 0 [0, 2] [[false]] #[decode vars 7] := by
  apply explore_eq_spec_all_seen
  · apply seenExt_insert
    intro v
    simp [emptySeen]
  · intro k hk
    simp only [List.mem_cons] at hk
    rcases hk with rfl | rfl | h
    · rw [Std.HashSet.contains_insert]
      simp [show outcomes vars [condA] (decode vars 0) = [false] by decide]
    · rw [Std.HashSet.contains_insert]
      simp [show outcomes vars [condA] (decode vars 2) = [false] by decide]
    · cases h

example : explore vars [condA] 2 [0, 1] emptySeen #[] =
    exploreSpec vars [condA] 2 [0, 1] [] #[] := by
  apply explore_eq_spec
  intro v
  simp [emptySeen]

#guard match explore vars [condA] 0 [0, 2] (Std.HashSet.insert emptySeen [false])
    #[decode vars 7] with
  | .ok [ρ] => ρ == decode vars 7
  | _ => false

#guard match explore vars [condA] 1 [0, 1] emptySeen #[] with
  | .error (.cap n) => n == 2
  | _ => false

end Silmaril.Wasm.Wax.Full.Conditions.ExploreGreedyTests
