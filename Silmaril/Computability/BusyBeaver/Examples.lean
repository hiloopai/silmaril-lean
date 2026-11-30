module

import Silmaril.Computability.BusyBeaver.Notation
import Silmaril.Computability.BusyBeaver.Bridge.Thms
meta import Silmaril.Computability.BusyBeaver.Notation
meta import Silmaril.Computability.BusyBeaver.Defs

namespace Silmaril.Computability.BusyBeaver

private def haltWithin (source : String) (fuel : Nat) : Except NotationError (Option Nat) :=
  (Program.parse source).map fun program => program.machine.haltWithin fuel

-- A missing transition consumes one step, and a bounded timeout is distinct from a parse error.
#guard haltWithin "---" 0 = .ok none
#guard haltWithin "---" 1 = .ok (some 1)
#guard haltWithin "0RA" 80 = .ok none
-- B is outside a one-row table and is treated as an explicit halt marker.
#guard haltWithin "0LB" 1 = .ok (some 1)

-- BB(2) shift champion (bbchallenge wiki, BB(2), Champions).
#guard haltWithin "1RB1LB_1LA1RZ" 5 = .ok none
#guard haltWithin "1RB1LB_1LA1RZ" 6 = .ok (some 6)
#guard haltWithin "1RB1LB_1LA---" 10 = .ok (some 6)

-- Write at zero, move left, then move right and read the earlier write.
#guard ((Program.parse "1LB---_0RA---").map fun program =>
  match program.machine.runFor 5 Machine.initial with
  | .running _ => none
  | .halted remaining last => some (remaining, last.state.val, last.head, last.tape.head.val)) =
    .ok (some (2, 0, 0, 1))

-- The format examples in §2, Figures 1(a) and 2(a) of the BB(5) paper.
private def dimensions (source : String) : Except NotationError (Nat × Nat) :=
  (Program.parse source).map fun program => (program.maxState + 1, program.maxSymbol + 1)

#guard dimensions "1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA" = .ok (5, 2)
#guard dimensions "1RB2LA1RA1RA_1LB1LA3RB---" = .ok (2, 4)

#guard haltWithin "" 1 = .error (.invalidSymbolCount 0)
#guard haltWithin "0RA_" 1 = .error (.wrongRowWidth 1 1 0)
#guard haltWithin "0RA_0RA0RA" 1 = .error (.wrongRowWidth 1 1 2)
#guard haltWithin "0RA_1R" 1 = .error (.malformedCell 1 0)
#guard haltWithin "0SA" 1 = .error (.malformedCell 0 0)
#guard haltWithin "0Ra" 1 = .error (.malformedCell 0 0)
#guard haltWithin "0RA " 1 = .error (.malformedCell 0 1)
#guard haltWithin "1RZ" 1 = .error (.invalidWrite 0 0 1)
#guard (Table.elaborate ⟨#[#[.instruction 0 .right 26]]⟩).toOption.isNone

example : 1 ∈ (⟨fun _ _ => none⟩ : Machine Unit Unit).haltTime := by
  apply (Machine.mem_haltTime_iff _ 1).2
  exact ⟨Machine.initial, rfl, rfl⟩

end Silmaril.Computability.BusyBeaver
