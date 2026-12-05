module

import Silmaril.Wasm.Wax.Full.Conditions.PrunedGuarantees
meta import Silmaril.Wasm.Wax.Full.Conditions.PrunedGuarantees

namespace Silmaril.Wasm.Wax.Full.Conditions.PrunedGuaranteesTests

private def key (n : Nat) : Bool := n % 2 == 0

example : greedyFirst key ([0, 1, 2, 3] : List Nat) = [0, 1] := by decide

example : greedyFirst key ([0, 2, 4] : List Nat) = [0] := by
  apply greedyFirst_constant_block
  intro y hy
  simp at hy
  rcases hy with rfl | rfl <;> rfl

example : greedyFrom key [true] ([0, 2, 1, 4] : List Nat) = ([false, true], [1]) := by decide

#guard greedyFrom key [true]
    ([[0, 2], [1, 3], [4, 6]] : List (List Nat)).flatten ==
    greedyFrom key [true] (blockHeads [[0, 2], [1, 3], [4, 6]])

#guard greedyFrom key [true]
    ([[0, 2], [1, 3], [4, 6]] : List (List Nat)).flatten == ([false, true], [1])
#guard greedyFrom key [true] (blockHeads [[0, 2], [1, 3], [4, 6]]) ==
    ([false, true], [1])

example : blockHeads ([[0, 2], [1, 3], [4]] : List (List Nat)) = [0, 1, 4] := by decide

example : ([[0, 1], [2], [3, 4]] : List (List Nat)).length ≤
    ([[0, 1], [2], [3, 4]] : List (List Nat)).flatten.length := by
  apply nonempty_blocks_le_flatten_length
  simp [OrderedBlocks]

end Silmaril.Wasm.Wax.Full.Conditions.PrunedGuaranteesTests
