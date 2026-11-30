module

public import Silmaril.Computability.CappedSpace.CountdownHandoff.Thms

@[expose] public section

namespace Silmaril.Computability.CappedSpace.CountdownHandoff.Examples

def mark (d : Turing.Dir) : BusyBeaver.Machine Bool Bool where
  transition state _ := if state then none else some ⟨true, d, true⟩

private def observe (cfg : Config Bool Bool) : State Bool × Int × Cell Bool × Cell Bool × Cell Bool :=
  (cfg.state, cfg.head, cellAt cfg 0, cellAt cfg 1, cellAt cfg 2)

-- Use the real cutoff for a two-cell simulator. Fuel 15 becomes 14, and the
-- simulator writes a mark at the entry position before moving right.
example :
    ((machine ⟨0, 1⟩ 0 (mark .right)).runFrom 3
      (prepare false [] [false, false] (BinaryCountdown.cutoffBits (TapeWindow.count ⟨0, 1⟩ Bool Bool)))).map
      observe = some (.returned true, 2, (.lower, false), (.bit false, true), (.bit true, false)) := by decide

-- A leftward move reaches the physical lower marker without modifying it.
example : ((machine ⟨0, 1⟩ 1 (mark .left)).runFrom 3 (prepare false [false] [false] [true])).map
    observe = some (.returned true, 0, (.lower, false), (.bit false, true), (.upper, false)) := by decide

example : ((machine ⟨0, 1⟩ 0 (mark .right)).runFrom 4 (prepare false [] [false, false] [false])).map
    observe = some (.countdown (.done false) false, 1, (.lower, false), (.bit false, false), (.upper, false)) := by decide

-- The counter returns, but the one-cell logical window forbids the right move.
example : ((machine ⟨0, 0⟩ 0 (mark .right)).runFrom 3 (prepare false [] [false] [true])).isNone = true := by decide

end Silmaril.Computability.CappedSpace.CountdownHandoff.Examples
