module

public import Silmaril.Computability.BusyBeaver.Defs
public import Silmaril.Semantics.Cellular.RadiusOne.Defs
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.CellularAutomata

open Silmaril.Semantics.Cellular

/-- A head carries the machine state, including after an undefined attempt. -/
inductive Head (Q : Type)
  | live (state : Q)
  | halted (state : Q)
  deriving DecidableEq, Fintype

/-- Finite machine state and symbol types give a finite cellular alphabet. -/
structure Cell (Q Γ : Type) where
  symbol : Γ
  marker : Option (Head Q)
  deriving DecidableEq, Fintype

variable {Q Γ : Type}

/-- A head enters from a neighbor when that neighbor executes a defined transition in
the specified direction. -/
def incoming (m : Machine Q Γ) (dir : Turing.Dir) (neighbor : Cell Q Γ) :
    Option (Head Q) :=
  match neighbor.marker with
  | some (.live q) => (m.transition q neighbor.symbol).bind fun i =>
      if i.move = dir then some (.live i.target) else none
  | _ => none

/-- A live center writes and sends its head away, or marks itself halted on an undefined
attempt. A halted center persists. A center without a head keeps its symbol and accepts
an incoming head. On rows with multiple heads, an existing center head takes precedence,
and a head arriving from the left takes precedence over one arriving from the right. -/
def localRule (m : Machine Q Γ) : RadiusOne.LocalRule (Cell Q Γ) := fun left center right =>
  match center.marker with
  | some (.live q) =>
      match m.transition q center.symbol with
      | some i => ⟨i.write, none⟩
      | none => ⟨center.symbol, some (.halted q)⟩
  | some (.halted _) => center
  | none => ⟨center.symbol, (incoming m .right left).orElse fun _ => incoming m .left right⟩

/-- A row signals a halt when a halted head is present at some cell. -/
def HasHalted (row : RadiusOne.Config (Cell Q Γ)) : Prop :=
  ∃ i q, (row i).marker = some (.halted q)

variable [Inhabited Γ]

/-- Place the head marker at the absolute machine head position. -/
def encodeWith (marker : Head Q) (c : Config Q Γ) : RadiusOne.Config (Cell Q Γ) := fun i =>
  ⟨c.tape.nth (i - c.head), if i = c.head then some marker else none⟩

/-- Encode a starting or running machine configuration. -/
def encode (c : Config Q Γ) : RadiusOne.Config (Cell Q Γ) :=
  encodeWith (.live c.state) c

/-- Encode the last machine configuration after an undefined attempt. -/
def encodeHalted (c : Config Q Γ) : RadiusOne.Config (Cell Q Γ) :=
  encodeWith (.halted c.state) c

/-- Start at cell zero, with the input on the tape starting at that cell. -/
def inputConfig (q : Q) (input : List Γ) : Config Q Γ :=
  ⟨q, 0, Turing.Tape.mk₁ input⟩

/-- A finite input with a live head at zero and a blank exterior. -/
def inputRow (q : Q) (input : List Γ) : RadiusOne.Config (Cell Q Γ) := fun i =>
  ⟨if i < 0 then default else input.getI i.toNat, if i = 0 then some (.live q) else none⟩

end Silmaril.Computability.BusyBeaver.CellularAutomata
