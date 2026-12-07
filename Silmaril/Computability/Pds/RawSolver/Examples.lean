module

public import Silmaril.Computability.Pds.RawSolver.Thms
public import Silmaril.Computability.Pds.PackSolver.Examples

/-!
# The raw PDS solver, run in the kernel

The whole program — validator, packer, handoff, prepared query machine, answer read — started
by `Turing.initList` on actual raw bits, stepped by the real `Turing.TM2.step` to its halt.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace Silmaril.Computability.Pds.RawSolver.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.PackSolver
open Silmaril.Computability.Pds.PackSolver.Examples
open Silmaril.Computability.Pds.RawSolver
open Turing

/-- The raw solver on `bs`: the halting count and its answer. -/
def solve (bs : List Bool) : Option (Nat × Bool) :=
  (runTo rawProgram 10000 0 (Turing.initList rawTM bs)).map fun p => (p.1, answerOf p.2)

/-- **Accepting**: a valid query whose configuration reaches the target set. -/
example : solve (tokensBits (encQuery qA)) = some (3085, true) := by decide

/-- **Rejecting a valid query**: decided by the prepared query machine. -/
example : solve (tokensBits (encQuery qR)) = some (2546, false) := by decide

/-- **Rejecting an invalid query** — the queried state is not a control root — before the packer
ever runs. -/
def qI : Query := { qA with queryState := Sum.inr 0 }

example : Checker.valid qI = false := by decide

example : solve (tokensBits (encQuery qI)) = some (1483, false) := by decide

/-- **Rejecting raw bits that are no query**: a truncation, a trailing odd bit, a trailing
token. -/
example : solve ((tokensBits (encQuery qA)).take 20) = some (26, false) := by decide

example : solve (tokensBits (encQuery qA) ++ [true]) = some (50, false) := by decide

example : solve (tokensBits (encQuery qA ++ [.s])) = some (50, false) := by decide

/-- **Repeated declarations**: a valid query declaring `inl 0` twice. The packer normalizes
the declarations on the machine, and the answer is the exact one. -/
def qDup : Query := { qA with states := [Sum.inl 0, Sum.inl 0] }

example : Checker.valid qDup = true ∧ Checker.decideEncodedReach (encQuery qDup) = true := by
  decide

set_option maxHeartbeats 2000000 in
example : solve (tokensBits (encQuery qDup)) = some (3366, true) := by decide

/-- The decision theorem, on the repeated-declaration raw bits: `rawSolver` returns within the
clock, and its answer is `rawReach`. -/
example : ∃ result steps,
    Represent.RawReturns rawSolver (tokensBits (encQuery qDup)) result steps ∧
    steps ≤ rawClock.exponentialBudget (tokensBits (encQuery qDup)).length ∧
    (result = true ↔ RawClass.rawReach (tokensBits (encQuery qDup))) :=
  rawSolver_decides _

/-- And the class statement it gives. -/
example : Complexity.EXPTIME .binary (Represent.natLanguage RawClass.rawReach) :=
  exptime_rawReach

end Silmaril.Computability.Pds.RawSolver.Examples

end
