module

import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Thms
import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Protocol.Defs

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceUB

private def w : Action Nat := .mem (.store 0 7 [1, 2])
private def r : Action Nat := .mem (.load 1 8 [2])

-- The last byte overlaps. Both orders race under the conflict policy.
example : clean .conflict [] [w, r] = false := by decide
example : clean .conflict [] [r, w] = false := by decide
example : clean .writesOnly [] [w, r] = true := by decide
example : clean .writesOnly [] [w, .mem (.store 1 8 [2])] = false := by decide
example : clean .conflict [] [w, .mem (.store 1 9 [0]), .mem (.store 2 8 [])] = true := by decide
example : clean .conflict [] [r, .mem (.load 0 8 [2])] = true := by decide
example : clean .conflict [] [w, .mem (.fence 0), .mem (.fence 1), r] = false := by decide

private def handoff : List (Action Nat) :=
  [.sync 0 (.acquire 2), w, .sync 0 (.release 2), .sync 1 (.acquire 2)]

example : clean .conflict [] (handoff ++ [r]) = true := by decide
-- The second occurrence of the same write is outside the critical section.
example : clean .conflict [] (handoff ++ [w, r]) = false := by decide
example : clean .conflict [] [w, .sync 0 (.spawn 1), r, .sync 1 .finish,
    .sync 0 (.join 1), w] = true := by decide
example : clean .conflict [] [w, .sync 0 (.spawn 1), r, .sync 1 .finish, w] = false := by decide

open Protocol

private def start : World Nat := initial (· == 0)

private def runSync (ops : List (Nat × Sync Nat)) : Bool :=
  (ops.foldlM (fun s (a : Nat × Sync Nat) => next s a.1 a.2) start).isSome

example : runSync [(0, .spawn 1), (1, .acquire 4), (1, .release 4), (0, .acquire 4),
    (1, .finish), (0, .join 1)] = true := by decide
example : runSync [(0, .spawn 1), (0, .join 1)] = false := by decide
example : runSync [(0, .spawn 1), (1, .finish), (0, .join 1), (0, .spawn 1)] = false := by decide
example : runSync [(0, .spawn 1), (0, .acquire 4), (1, .acquire 4)] = false := by decide
example : runSync [(0, .spawn 1), (0, .acquire 4), (1, .release 4)] = false := by decide

end Silmaril.Machine.MemInterface.V2.Sail.RaceUB
