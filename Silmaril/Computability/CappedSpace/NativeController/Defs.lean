module

public import Silmaril.Computability.CappedSpace.CountdownHandoff.Defs

@[expose] public section

namespace Silmaril.Computability.CappedSpace.NativeController

/-- This controller specializes the simulator to the two logical cells at
zero and one, with two control states and a binary simulator alphabet. -/
def simulationWindow : TapeWindow.Window := ⟨0, 1⟩

/-- Positions zero and five hold the counter markers. Positions one through
four hold the counter digits. Simulator cells share positions one and two. -/
def physicalWindow : TapeWindow.Window := ⟨0, 5⟩

abbrev Cell := CountdownHandoff.Cell Bool
abbrev Simulator := BusyBeaver.Machine Bool Bool

structure Pending where
  atRight : Bool
  write : Bool
  target : Bool
  deriving DecidableEq

inductive State where
  | ready (state atRight : Bool)
  | enter (pending : Pending)
  | counter (phase : BinaryCountdown.State) (pending : Pending)
  | writeBack (pending : Pending)
  | halted (accepted : Bool)
  deriving DecidableEq

def inward (atRight : Bool) : Turing.Dir := if atRight then .left else .right

/-- One round's native instructions, with undefined entries at its return to
`ready` and at a terminal outcome. -/
def kernel : BusyBeaver.Machine State Cell where
  transition
    | .enter p, cell => some ⟨cell, .right, .counter .borrow p⟩
    | .counter (.done false) _, cell => some ⟨cell, .left, .halted false⟩
    | .counter (.done true) p, cell =>
      if p.atRight then some ⟨cell, .right, .writeBack p⟩
      else some ⟨(cell.1, p.write), .right, .ready p.target true⟩
    | .counter phase p, cell =>
      (BinaryCountdown.machine.transition phase cell.1).map fun i =>
        ⟨(i.write, cell.2), i.move, .counter i.target p⟩
    | .writeBack p, cell => some ⟨(cell.1, p.write), .left, .ready p.target false⟩
    | _, _ => none

/-- The native repeated-round controller. It observes an undefined simulated
instruction and rejects an outward move at `ready`, before entering the
counter. A live inward move writes the simulator only after a positive
counter return. The two source positions use fixed trips to counter cell one. -/
def machine (m : Simulator) (accept : Bool → Bool) : BusyBeaver.Machine State Cell where
  transition
    | .ready q atRight, cell =>
      let stop := fun accepted => some ⟨cell, .left, .halted accepted⟩
      match m.transition q cell.2 with
      | none => stop (accept q)
      | some i =>
        if i.move = inward atRight then
          let pending : Pending := ⟨atRight, i.write, i.target⟩
          some ⟨cell, .left, if atRight then .counter .borrow pending else .enter pending⟩
        else stop false
    | state, cell => kernel.transition state cell

/-- The prepared native blank simulator with its four cutoff bits. -/
def initial : BusyBeaver.Config State Cell :=
  let prepared := CountdownHandoff.prepare false [] [false, false]
    (BinaryCountdown.cutoffBits (TapeWindow.count simulationWindow Bool Bool))
  ⟨.ready false false, prepared.head, prepared.tape⟩

end Silmaril.Computability.CappedSpace.NativeController
