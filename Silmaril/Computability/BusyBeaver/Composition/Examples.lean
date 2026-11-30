module

import Silmaril.Computability.BusyBeaver.Composition.Thms
import Silmaril.Computability.BusyBeaver.Notation
meta import Silmaril.Computability.BusyBeaver.Composition.Compiler.Defs
meta import Silmaril.Computability.BusyBeaver.Notation

namespace Silmaril.Computability.BusyBeaver

private def compiledHaltWithin (g : Gate) (left right : String) (fuel : Nat) :
    Except NotationError (Option Nat) := do
  let p ← Program.parse left
  let q ← Program.parse right
  return (p.compose g q).machine.haltWithin fuel

-- Dovetailing reaches either immediate halt even while the other machine moves forever.
#guard (compiledHaltWithin .either "0RA" "---" 64).toOption.any Option.isSome
#guard (compiledHaltWithin .either "---" "0RA" 64).toOption.any Option.isSome
#guard compiledHaltWithin .both "0RA" "---" 64 = .ok none

-- The compiled AND continues after the first halt.
#guard (compiledHaltWithin .both "---" "0RB_---" 80).toOption.any Option.isSome

-- Even the smallest operands use an expanded alphabet on the generated tape.
#guard ((Program.parse "---").map fun p => (p.haltAnd p).maxSymbol + 1) = .ok 33

private def roundHaltedWithin (g : Gate) (left right : String) (fuel : Nat) :
    Except NotationError Bool := do
  let p ← Program.parse left
  let q ← Program.parse right
  return !(Composition.run g p.machine q.machine fuel).any (fun c => c.l.isSome)

-- The second source writes at zero, moves left, and returns to read its write.
-- Three source attempts and one explicit TM2 halt consume four transitions.
#guard roundHaltedWithin .both "---" "1LB---_0RA---" 3 = .ok false
#guard roundHaltedWithin .both "---" "1LB---_0RA---" 4 = .ok true

end Silmaril.Computability.BusyBeaver
