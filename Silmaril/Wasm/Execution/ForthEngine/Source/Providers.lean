module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Semantics
public import Silmaril.Wasm.Execution.ForthEngine.Machine.Spec

/-! # Source execution with changing registrations and external state -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Source

variable {W E : Type}

structure Config (W : Type) where
  state : State
  pages : Nat
  world : W

def State.size (s : State) (p : Program) : Nat :=
  max p.size (max s.data.length s.saved.length)

def reserve (pages : Nat) (req : Machine.Request) : Nat :=
  max pages (Memory.pagesFor (req.rest.length + req.outputs))

/-- A trap or throw keeps the old logical state. Pages already reserved
and side effects of the provider survive. -/
inductive Handles (p : Program) (provider : Machine.Provider W E) (c : Config W) :
    Signal → Config W → Machine.Signal E → Prop where
  | local (r) : Handles p provider c (.done r)
      ⟨r.1, max c.pages (Memory.pagesFor (r.1.size p)), c.world⟩ (.status r.2)
  | values {req k w xs} (h : provider c.world req.id req.args w (.values xs))
      (arity : xs.length = req.outputs) : Handles p provider c (.external req k)
        ⟨c.state.commit req k xs, reserve c.pages req, w⟩ (.status .ok)
  | trap {req k w} (h : provider c.world req.id req.args w .trap) :
      Handles p provider c (.external req k) ⟨c.state, reserve c.pages req, w⟩ .trap
  | thrown {req k w e} (h : provider c.world req.id req.args w (.thrown e)) :
      Handles p provider c (.external req k) ⟨c.state, reserve c.pages req, w⟩ (.thrown e)

def Transition (p : Program) (b : Bounds) (arity : W → Cell → Option (Nat × Nat))
    (provider : Machine.Provider W E) (permit : Nat → Bool) (c d : Config W)
    (signal : Machine.Signal E) : Prop :=
  let env : Machine.Env := {arity := arity c.world, need := Machine.space c.pages permit}
  Handles p provider c (openStep p b env c.state) d signal

structure ConfigRel (r : Resident) (c : Config W) (d : Machine.Config W) : Prop where
  state : Related r c.state d.state
  pages : c.pages = d.pages
  world : c.world = d.world

end Silmaril.Wasm.Execution.ForthEngine.Source
