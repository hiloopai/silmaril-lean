module

public import Silmaril.Logic.Halting.Institution.Defs
public import Cslib.Computability.Machines.Turing.SingleTape.Deterministic

/-! # Halting for CSLib deterministic single-tape Turing machines -/

@[expose] public section

namespace Silmaril.Logic.Halting.Turing

open Cslib.Turing

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- A machine and its input word in the machine's tape alphabet. -/
structure Call (Symbol : Type) [Inhabited Symbol] [Fintype Symbol] where
  machine : SingleTapeTM Symbol
  input : List Symbol

/-- Halt when a finite execution reaches the distinguished terminal state.
The tape can have any contents and the head can be at any position. -/
def computation : Computation.{1, 0} (Call Symbol) where
  Witness c := c.machine.Cfg
  accepts c final := final.state = none ∧
    Relation.ReflTransGen c.machine.TransitionRelation (c.machine.initCfg c.input) final

/-- The format's halting model at a fixed tape alphabet. -/
def family (Symbol : Type) [Inhabited Symbol] [Fintype Symbol] : ModelFamily.{1} :=
  ModelFamily.single (computation (Symbol := Symbol))

end Silmaril.Logic.Halting.Turing
