module

public import Silmaril.Computability.CappedSpace.TapeWindow.Defs

@[expose] public section

namespace Silmaril.Computability.CappedSpace.BinaryCountdown

/-- The blank symbol and the two markers are distinct from both binary digits. -/
inductive Symbol where
  | blank
  | lower
  | upper
  | bit (digit : Bool)
  deriving DecidableEq

instance : Inhabited Symbol := ⟨.blank⟩

instance : Fintype Symbol where
  elems := {.blank, .lower, .upper, .bit false, .bit true}
  complete symbol := by
    cases symbol with
    | blank => decide
    | lower => decide
    | upper => decide
    | bit digit => cases digit <;> decide

/-- The result bit is true exactly when a positive counter was decremented. -/
inductive State where
  | borrow
  | rewind (ok : Bool)
  | done (ok : Bool)
  deriving DecidableEq

instance : Fintype State where
  elems := {.borrow, .rewind false, .rewind true, .done false, .done true}
  complete state := by
    cases state with
    | borrow => decide
    | rewind ok => cases ok <;> decide
    | done ok => cases ok <;> decide

/-- Scan across low zero bits, turning them into ones, until the borrow is
discharged. If the scan reaches the upper marker, restore the zero word while
rewinding. Both exits cross the lower marker back to the entry position. -/
def machine : BusyBeaver.Machine State Symbol where
  transition
    | .borrow, .bit false => some ⟨.bit true, .right, .borrow⟩
    | .borrow, .bit true => some ⟨.bit false, .left, .rewind true⟩
    | .borrow, .upper => some ⟨.upper, .left, .rewind false⟩
    | .rewind ok, .bit _ => some ⟨.bit ok, .left, .rewind ok⟩
    | .rewind ok, .lower => some ⟨.lower, .right, .done ok⟩
    | _, _ => none

/-- The left side is stored nearest to the head first. The right side includes
the scanned cell. The coordinate origin is the left end of the two lists. -/
def cursor (state : State) (left right : List Symbol) : BusyBeaver.Config State Symbol :=
  ⟨state, left.length, Turing.Tape.mk₂ left right⟩

/-- Initial marker-delimited counter, with low bits first. The head is at
coordinate one, on the upper marker when the word is empty. -/
def input (bits : List Bool) : BusyBeaver.Config State Symbol :=
  cursor .borrow [.lower] (bits.map Symbol.bit ++ [.upper])

/-- The return tape uses the input layout and head position. -/
def output (ok : Bool) (bits : List Bool) : BusyBeaver.Config State Symbol :=
  cursor (.done ok) [.lower] (bits.map Symbol.bit ++ [.upper])

def workWindow (width : Nat) : TapeWindow.Window := ⟨0, width + 1⟩

/-- Saturating subtract-one on an unsigned little-endian word, with a result
bit distinguishing success from an already exhausted counter. -/
def subtractOne : List Bool → Bool × List Bool
  | [] => (false, [])
  | true :: rest => (true, false :: rest)
  | false :: rest =>
    let result := subtractOne rest
    (result.1, result.1 :: result.2)

def value : List Bool → Nat
  | [] => 0
  | b :: rest => b.toNat + 2 * value rest

/-- Fixed-width encoding, discarding digits above the supplied width. -/
def encode : Nat → Nat → List Bool
  | 0, _ => []
  | width + 1, n => (n % 2 == 1) :: encode width (n / 2)

/-- Encode the inclusive CappedSpace fuel `count - 1`. Zero uses one digit. -/
def cutoffBits (count : Nat) : List Bool :=
  encode ((count - 1).log2 + 1) (count - 1)

end Silmaril.Computability.CappedSpace.BinaryCountdown
