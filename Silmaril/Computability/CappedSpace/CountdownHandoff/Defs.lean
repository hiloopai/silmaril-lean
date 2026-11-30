module

public import Silmaril.Computability.CappedSpace.BinaryCountdown.Defs

@[expose] public section

namespace Silmaril.Computability.CappedSpace.CountdownHandoff

open Silmaril.Semantics.Operational (StepsN)

/-- Each physical work cell holds one counter symbol and one simulator symbol. -/
abbrev Cell (Γ : Type) := BinaryCountdown.Symbol × Γ

inductive State (Q : Type) where
  | countdown (counter : BinaryCountdown.State) (saved : Q)
  | returned (state : Q)
  deriving DecidableEq

abbrev Config (Q Γ : Type) [Inhabited Γ] := BusyBeaver.Config (State Q) (Cell Γ)

variable {Q Γ : Type} [Inhabited Γ]

def counterTrack : Turing.PointedMap (Cell Γ) BinaryCountdown.Symbol := ⟨Prod.fst, rfl⟩

def simulatorTrack : Turing.PointedMap (Cell Γ) Γ := ⟨Prod.snd, rfl⟩

/-- Pair two preloaded track segments, padding the shorter one with blanks. -/
def pack (counter : List BinaryCountdown.Symbol) (simulator : List Γ) : List (Cell Γ) :=
  (counter ++ List.replicate (simulator.length - counter.length) default).zip
    (simulator ++ List.replicate (counter.length - simulator.length) default)

/-- Align the simulator head with the counter entry at physical coordinate
one. The left track segments are nearest-first and the right ones include the
current cell. -/
def prepare (state : Q) (left right : List Γ) (bits : List Bool) : Config Q Γ :=
  ⟨.countdown .borrow state, 1,
    Turing.Tape.mk₂ (pack [.lower] left) (pack (bits.map BinaryCountdown.Symbol.bit ++ [.upper]) right)⟩

/-- Physical extent of the prepared pair of tracks, using their shared origin. -/
def workWindow (left right digits : Nat) : TapeWindow.Window :=
  ⟨left - 1, max (digits + 1) right⟩

def counterView (phase : BinaryCountdown.State) (c : Config Q Γ) :
    BusyBeaver.Config BinaryCountdown.State BinaryCountdown.Symbol :=
  ⟨phase, c.head, c.tape.map counterTrack⟩

def simulatorSource (state : Q) (anchor : Int) (left right : List Γ) : BusyBeaver.Config Q Γ :=
  ⟨state, anchor, Turing.Tape.mk₂ left right⟩

def simulatorView (state : Q) (anchor : Int) (c : Config Q Γ) : BusyBeaver.Config Q Γ :=
  ⟨state, anchor + (c.head - 1), c.tape.map simulatorTrack⟩

/-- Read a physical coordinate independently of the current head position. -/
def cellAt (c : Config Q Γ) (position : Int) : Cell Γ := c.tape.nth (position - c.head)

/-- Run the counter, then use its successful return to perform one guarded
native simulator instruction. The saved logical head is `anchor`. An
exhausted counter, undefined instruction, or guard failure stops this phase. -/
def machine (window : TapeWindow.Window) (anchor : Int) (simulator : BusyBeaver.Machine Q Γ) :
    BusyBeaver.Machine (State Q) (Cell Γ) where
  transition
    | .returned _, _ | .countdown (.done false) _, _ => none
    | .countdown (.done true) state, (counter, symbol) =>
      (simulator.transition state symbol).bind fun i =>
        if window.Contains (TapeWindow.moveHead i.move anchor) then
          some ⟨(counter, i.write), i.move, .returned i.target⟩
        else none
    | .countdown phase state, (counter, symbol) =>
      (BinaryCountdown.machine.transition phase counter).map fun i =>
        ⟨(i.write, symbol), i.move, .countdown i.target state⟩

/-- The decrement reaches its return point without changing a simulator cell. -/
def CounterRun (window : TapeWindow.Window) (anchor : Int) (simulator : BusyBeaver.Machine Q Γ)
    (state : Q) (left right : List Γ) (bits : List Bool) (n : Nat) (middle : Config Q Γ) : Prop :=
  let start := prepare state left right bits
  let w := workWindow left.length right.length bits.length
  let run := machine window anchor simulator
  let result := BinaryCountdown.subtractOne bits
  StepsN (TapeWindow.WindowStep w run) n start middle ∧
    middle.state = .countdown (.done result.1) state ∧
    counterView (.done result.1) middle = BinaryCountdown.output result.1 result.2 ∧
    simulatorView state anchor middle = simulatorSource state anchor left right ∧
    (∀ p, (cellAt middle p).2 = (cellAt start p).2) ∧
    (result.1 = false → run.step middle = none)

/-- A complete prepared decrement followed by one fixed-window simulator
instruction. Both frame conditions use absolute physical coordinates. -/
def Round (window : TapeWindow.Window) (anchor : Int) (simulator : BusyBeaver.Machine Q Γ)
    (state : Q) (left right : List Γ) (bits : List Bool) (target : BusyBeaver.Config Q Γ) : Prop :=
  let w := workWindow left.length right.length bits.length
  let run := machine window anchor simulator
  ∃ n middle final,
    CounterRun window anchor simulator state left right bits n middle ∧
    (BinaryCountdown.subtractOne bits).1 = true ∧
    TapeWindow.WindowStep w run middle final ∧
    final.state = .returned target.state ∧ simulatorView target.state anchor final = target ∧
    (∀ p, (cellAt final p).1 = (cellAt middle p).1) ∧ run.step final = none

end Silmaril.Computability.CappedSpace.CountdownHandoff
