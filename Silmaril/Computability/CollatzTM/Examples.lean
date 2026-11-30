module

import Silmaril.Computability.CollatzTM.Thms
meta import Silmaril.Computability.CollatzTM.Defs
meta import Silmaril.Computability.BusyBeaver.Notation
meta import Silmaril.Computability.BusyBeaver.Defs

namespace Silmaril.Computability.CollatzTM

open BusyBeaver

-- The count includes the first undefined instruction.
example : machine.haltWithinFrom 2 (input 1) = none := by decide
example : machine.haltWithinFrom 3 (input 1) = some 3 := by decide
example : machine.haltWithinFrom 17 (input 2) = some 17 := by decide

-- Input 3 exercises the odd and even tape routines on the way to one.
#guard machine.haltWithinFrom 695 (input 3) = none
#guard machine.haltWithinFrom 696 (input 3) = some 696
#guard machine.haltWithinFrom 746 (input 6) = some 746
#guard (parseNotation? notationCode).bind (fun m => m.haltWithinFrom 696 (input 3)) = some 696
#guard (parseNotation? "---").isNone

-- Compare every row, including undefined entries, after rendering and parsing.
private def entries (m : Machine State Symbol) : List (List (Option (Nat × Bool × Nat))) :=
  List.ofFn fun q => List.ofFn fun s =>
    (m.transition q s).map fun i => (i.write.val, decide (i.move = .left), i.target.val)

#guard (parseNotation? notationCode).map entries = some (entries machine)

end Silmaril.Computability.CollatzTM
