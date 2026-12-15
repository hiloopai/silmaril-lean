module

public import Silmaril.Wasm.Execution.ForthEngine.Machine.Defs

/-! # Physical capacity and outcomes of open Forth steps -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Machine

/-- One record is reserved for the header, even for an empty machine. -/
def pagesFor (count : Nat) : Nat := count / 4096 + 1

/-- `permit delta` is the current outcome of requesting `delta` more pages.
An already allocated slot never consults the oracle. -/
def space (pages : Nat) (permit : Nat → Bool) (count : Nat) : Bool :=
  let required := pagesFor count
  if required ≤ pages then true
  else if required > 65536 then false
  else permit (required - pages)

def State.size (s : State) : Nat := max s.code.length (max s.data.length s.ret.length)

/-- Rejection of an instruction never commits a change to logical state. -/
def Safe (b : Bounds) (s : State) (r : State × Status) : Prop :=
  Fits b r.1 ∧ r.1.code = s.code ∧ (r.2 ≠ .ok → r.1 = s)

def Action.Valid (b : Bounds) (s : State) : Action → Prop
  | .done r => Safe b s r
  | .external req => req.rest.length + req.outputs ≤ b.data.toNat

/-- Reservation happens before invocation, even if the provider later traps. -/
def Action.pagesAfter (pages : Nat) : Action → Nat
  | .done r => max pages (pagesFor r.1.size)
  | .external req => max pages (pagesFor (req.rest.length + req.outputs))

structure Config (W : Type) where
  state : State
  pages : Nat
  world : W

def Config.Valid {W : Type} (b : Bounds) (c : Config W) : Prop :=
  Fits b c.state ∧ pagesFor c.state.size ≤ c.pages ∧ c.pages ≤ 65536

/-- A returned VM status, a trap, or a thrown exception with its payload. -/
inductive Signal (E : Type) where
  | status (s : Status)
  | trap
  | thrown (e : E)
  deriving DecidableEq, Repr

/-- The provider relation sees the current world, word index and arguments.
It can update the world even if it traps or throws. -/
inductive Reply (E : Type) where
  | values (xs : List Cell)
  | trap
  | thrown (e : E)
  deriving DecidableEq, Repr

abbrev Provider (W E : Type) := W → Cell → List Cell → W → Reply E → Prop

variable {W E : Type}

inductive Handles (provider : Provider W E) (c : Config W) :
    Action → Config W → Signal E → Prop where
  | local (r) : Handles provider c (.done r)
      ⟨r.1, (Action.done r).pagesAfter c.pages, c.world⟩ (.status r.2)
  | values {req w xs} (h : provider c.world req.id req.args w (.values xs))
      (arity : xs.length = req.outputs) : Handles provider c (.external req)
        ⟨commit c.state req xs, (Action.external req).pagesAfter c.pages, w⟩ (.status .ok)
  | trap {req w} (h : provider c.world req.id req.args w .trap) :
      Handles provider c (.external req)
        ⟨c.state, (Action.external req).pagesAfter c.pages, w⟩ .trap
  | thrown {req w e} (h : provider c.world req.id req.args w (.thrown e)) :
      Handles provider c (.external req)
        ⟨c.state, (Action.external req).pagesAfter c.pages, w⟩ (.thrown e)

/-- Re-evaluate registration and possible growth at the current store. -/
def environment (arity : W → Cell → Option (Nat × Nat))
    (permit : Nat → Bool) (c : Config W) : Env :=
  { arity := arity c.world, need := space c.pages permit }

/-- A single step in a session. Each step can use a new allocation decision. -/
def Transition (b : Bounds) (arity : W → Cell → Option (Nat × Nat))
    (provider : Provider W E) (permit : Nat → Bool) (c d : Config W) (signal : Signal E) : Prop :=
  Handles provider c (openStep b (environment arity permit c) c.state) d signal

end Silmaril.Wasm.Execution.ForthEngine.Machine
