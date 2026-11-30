module

import Silmaril.Computability.CollatzTM.Sequential.Thms
meta import Silmaril.Computability.CollatzTM.Sequential.Defs
meta import Silmaril.Computability.BusyBeaver.Beeping.Defs
meta import Silmaril.Computability.BusyBeaver.Defs

namespace Silmaril.Computability.CollatzTM.Sequential

open BusyBeaver

-- The machine is already in `beep` after 15 transitions and signals on attempt 16.
example : beeping.beepAt 15 = false := by decide
example : beeping.beepAt 16 = true := by decide
example : beeping.beepAt 17 = false := by decide

private def atBeep (fuel : Nat) (n : Nat) : Bool :=
  (machine.runFrom fuel Machine.initial).any fun c =>
    c.state == .beep && c.head == 1 &&
      ((List.range (n + 2)).map fun p => c.tape.nth ((p : Int) - c.head)) ==
        ((.anchor, .blank) :: List.replicate n (.mark, .blank) ++ [(.empty, .blank)])

-- Observe the saved track and cleared scratch before the first three exits.
#guard atBeep 15 1
#guard atBeep 49 2
#guard atBeep 815 3
#guard beepCount 815 = 2
#guard beepCount 816 = 3

-- Inputs 4 and 5 follow; the next orbit has started at this later bound.
#guard beeping.lastBeepWithin 1469 = some 890
#guard beeping.lastBeepWithin 2000 = some 1470
#guard beepCount 2000 = 5
#guard (machine.runFrom 2000 Machine.initial).any fun c =>
  match c.state with | .orbit _ _ => true | _ => false

end Silmaril.Computability.CollatzTM.Sequential
