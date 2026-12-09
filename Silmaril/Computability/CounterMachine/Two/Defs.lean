module

public import Silmaril.Computability.CounterMachine.Defs

/-!
# Two-counter machines

The two-counter specialization of `Silmaril.Computability.CounterMachine`. Its counters
are the plain fields `a` and `b` of a configuration rather than a function on `Fin 2`,
which is how Minsky's two-register machines are usually written and what makes them
convenient to compute with and to prove about.

`Thms` proves that this presentation is the `k = 2` case of the general model and
nothing else: `Machine.toGeneral` and `Config.toGeneral` commute with the step functions
in both directions, so every run notion — step counts, first-halt times, halting
configurations, the bounded evaluator — agrees. `Machine.ofGeneral` shows the embedding
is onto: every `CounterMachine.Machine Q 2` is the image of a two-counter machine.
-/

@[expose] public section

namespace Silmaril.Computability.CounterMachine.Two

/-- One instruction of a two-counter machine over control states `Q`. -/
inductive Instruction (Q : Type) where
  /-- Add one to counter `a`, then enter `target`. -/
  | incA (target : Q)
  /-- Add one to counter `b`, then enter `target`. -/
  | incB (target : Q)
  /-- Branch on counter `a`: subtract one and enter `positive`, or enter `zero`. -/
  | decAOrJump (positive zero : Q)
  /-- Branch on counter `b`: subtract one and enter `positive`, or enter `zero`. -/
  | decBOrJump (positive zero : Q)
  /-- Stop. -/
  | halt
  deriving DecidableEq, Repr

/-- A deterministic finite control over two counters. -/
structure Machine (Q : Type) where
  /-- The state the machine starts in. -/
  start : Q
  /-- The instruction of each control state. -/
  transition : Q → Instruction Q

/-- A configuration: the control state and the two counter contents. -/
structure Config (Q : Type) where
  /-- The current control state. -/
  state : Q
  /-- The content of the first counter. -/
  a : Nat
  /-- The content of the second counter. -/
  b : Nat
  deriving DecidableEq, Repr

namespace Machine

variable {Q : Type}

/-- Start the machine in its start state on the given counter contents. -/
def initial (m : Machine Q) (a b : Nat) : Config Q := ⟨m.start, a, b⟩

/-- Execute the instruction of the current state. `none` is the halt. -/
def step (m : Machine Q) (c : Config Q) : Option (Config Q) :=
  match m.transition c.state with
  | .incA target => some ⟨target, c.a + 1, c.b⟩
  | .incB target => some ⟨target, c.a, c.b + 1⟩
  | .decAOrJump positive zero =>
    match c.a with
    | 0 => some ⟨zero, 0, c.b⟩
    | v + 1 => some ⟨positive, v, c.b⟩
  | .decBOrJump positive zero =>
    match c.b with
    | 0 => some ⟨zero, c.a, 0⟩
    | v + 1 => some ⟨positive, c.a, v⟩
  | .halt => none

/-- Run at most `fuel` instructions from `c`. -/
def runFor (m : Machine Q) (fuel : Nat) (c : Config Q) : Dynamics.Result (Config Q) :=
  Dynamics.runFor m.step fuel c

/-- The configuration after `n` instructions from `c`, if there are that many. -/
def runFrom (m : Machine Q) (n : Nat) (c : Config Q) : Option (Config Q) :=
  Dynamics.iterate m.step n c

/-- First-halt time of the run from `c`, counting the halt itself. -/
def FirstHaltFrom (m : Machine Q) (c : Config Q) (n : Nat) : Prop :=
  Dynamics.FirstHalt m.step c n

/-- The run from `c` reaches `last` and halts there. -/
def HaltsWithFrom (m : Machine Q) (c last : Config Q) : Prop :=
  Dynamics.HaltsWith m.step c last

/-- Executable bounded realization of `haltTimeFrom`. -/
def haltWithinFrom (m : Machine Q) (fuel : Nat) (c : Config Q) : Option Nat :=
  Dynamics.haltWithin m.step fuel c

/-- Partial first-halt time of the run from `c`. -/
def haltTimeFrom (m : Machine Q) (c : Config Q) : Part Nat :=
  Dynamics.haltTime m.step c

/-- The configuration after `n` instructions on the inputs, if there are that many. -/
def run (m : Machine Q) (a b : Nat) (n : Nat) : Option (Config Q) :=
  m.runFrom n (m.initial a b)

/-- First-halt time on the inputs, counting the halt itself. -/
def FirstHalt (m : Machine Q) (a b : Nat) (n : Nat) : Prop :=
  m.FirstHaltFrom (m.initial a b) n

/-- Executable bounded realization of `haltTime`. -/
def haltWithin (m : Machine Q) (a b : Nat) (fuel : Nat) : Option Nat :=
  m.haltWithinFrom fuel (m.initial a b)

/-- Partial first-halt time on the inputs. -/
def haltTime (m : Machine Q) (a b : Nat) : Part Nat :=
  m.haltTimeFrom (m.initial a b)

end Machine

/-! ## The embedding into the `k = 2` model

Counter `0` is `a` and counter `1` is `b`. -/

/-- Counter contents as a function on `Fin 2`. -/
def counters (a b : Nat) : Fin 2 → Nat
  | 0 => a
  | 1 => b

/-- The `k = 2` instruction this instruction denotes. -/
def Instruction.toGeneral {Q : Type} : Instruction Q → CounterMachine.Instruction Q 2
  | .incA target => .inc 0 target
  | .incB target => .inc 1 target
  | .decAOrJump positive zero => .decOrJump 0 positive zero
  | .decBOrJump positive zero => .decOrJump 1 positive zero
  | .halt => .halt

/-- The two-counter instruction a `k = 2` instruction denotes. -/
def Instruction.ofGeneral {Q : Type} : CounterMachine.Instruction Q 2 → Instruction Q
  | .inc r target => if r = 0 then .incA target else .incB target
  | .decOrJump r positive zero =>
    if r = 0 then .decAOrJump positive zero else .decBOrJump positive zero
  | .halt => .halt

/-- The `k = 2` machine this two-counter machine denotes. -/
def Machine.toGeneral {Q : Type} (m : Machine Q) : CounterMachine.Machine Q 2 where
  start := m.start
  transition q := (m.transition q).toGeneral

/-- The two-counter machine a `k = 2` machine denotes. -/
def Machine.ofGeneral {Q : Type} (m : CounterMachine.Machine Q 2) : Machine Q where
  start := m.start
  transition q := Instruction.ofGeneral (m.transition q)

/-- The `k = 2` configuration this two-counter configuration denotes. -/
def Config.toGeneral {Q : Type} (c : Config Q) : CounterMachine.Config Q 2 :=
  ⟨c.state, counters c.a c.b⟩

/-- The two-counter configuration a `k = 2` configuration denotes. -/
def Config.ofGeneral {Q : Type} (c : CounterMachine.Config Q 2) : Config Q :=
  ⟨c.state, c.counters 0, c.counters 1⟩

end Silmaril.Computability.CounterMachine.Two
