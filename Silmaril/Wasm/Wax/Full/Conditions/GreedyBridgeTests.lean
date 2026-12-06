module

import Silmaril.Wasm.Wax.Full.Conditions.GreedyBridge
meta import Silmaril.Wasm.Wax.Full.Conditions.GreedyBridge

namespace Silmaril.Wasm.Wax.Full.Conditions.GreedyBridgeTests

private def seen : Std.HashSet (List Bool) := Std.HashSet.insert (∅) []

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

end Silmaril.Wasm.Wax.Full.Conditions.GreedyBridgeTests
