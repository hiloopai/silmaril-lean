module

public import Silmaril.Computability.CollatzTM.Defs
public import Silmaril.Computability.BusyBeaver.Thms
import Silmaril.Proofs.Computability.CollatzTM.Correctness

public section

namespace Silmaril.Computability.CollatzTM

/-- A positive input above one executes a nonempty segment to the encoding of its next
Collatz value. The new boundary can lie at a different cell. -/
theorem run_to_next (n : Nat) (hn : 1 < n) (x : Int) :
    ∃ steps > 0, ∃ y, machine.runFrom steps (inputAt x n) = some (inputAt y (collatzStep n)) :=
  Proofs.run_to_next n hn x

/-- Starting with the encoding of any positive `n`, the machine first halts at some finite
time exactly when the ordinary Collatz orbit of `n` visits one. The orbit may visit one at
iteration zero. -/
theorem first_halt_iff (n : Nat) (hn : 0 < n) (x : Int) :
    (∃ steps, machine.FirstHaltFrom (inputAt x n) steps) ↔ ∃ k, (collatzStep^[k]) n = 1 :=
  Proofs.first_halt_iff n hn x

end Silmaril.Computability.CollatzTM
