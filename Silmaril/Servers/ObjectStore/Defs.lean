module

public import Silmaril.Servers.State.Defs

@[expose] public section

/-!
# One object key

Clients observe calls and matched returns, including their order. Routing, handler execution
and replica refresh are internal. An invocation may overlap other invocations, and a finite
history may end with pending calls. The models start with an absent object.
-/

namespace Silmaril.Servers.ObjectStore

open State

inductive Request (Value : Type) where
  | get
  | put (value : Value)
  | delete

deriving DecidableEq

inductive Response (Value : Type) where
  | value (contents : Option Value)
  | ack

deriving DecidableEq

/-- An ordered call/return history of one object key. Request identities match returns to calls. -/
abbrev History (Value : Type) := Hist (Request Value) (Response Value)

variable {Value : Type}

/-- A whole-object register. Deleting an absent object also succeeds. -/
def registerStep (contents : Option Value) : Request Value → Response Value × Option Value
  | .get => (.value contents, contents)
  | .put value => (.ack, some value)
  | .delete => (.ack, none)

def register : Atomic (Option Value) (Request Value) (Response Value) :=
  Atomic.ofFun registerStep

/-- Calls are executed once at an atomic point between invocation and response, if answered. -/
def strong (Value : Type) : Server (Request Value) (Response Value) :=
  Server.closed register none

/-- `others` counts the replicas in addition to replica zero. -/
abbrev Replica (others : Nat) := Fin (others + 1)

/-- `latest` is the last executed mutation in a single authoritative order. Each replica
holds a snapshot of that order. Its contents can be absent after a delete. -/
structure ReplicaState (Value : Type) (others : Nat) where
  latest : Option Value
  copies : Replica others → Option Value

variable {others : Nat}

/-- Pull the current authoritative contents into one replica. A refresh can skip intermediate
writes and cannot deliver an old packet after a newer one. -/
def ReplicaState.refresh (s : ReplicaState Value others) (r : Replica others) :
    ReplicaState Value others :=
  { s with copies := fun i => if i = r then s.latest else s.copies i }

/-- Every call can use any replica. Mutations take effect at the authority and at the serving
replica together. The acknowledgement need not wait for any other replica. -/
def ReplicaState.handleAt (s : ReplicaState Value others) (r : Replica others) :
    Request Value → Response Value × ReplicaState Value others
  | .get => (.value (s.copies r), s)
  | .put value => (.ack, ({ s with latest := some value }).refresh r)
  | .delete => (.ack, ({ s with latest := none }).refresh r)

/-- Finite safety model with nondeterministic routing and refresh. -/
def replicated (Value : Type) (others : Nat) : Server (Request Value) (Response Value) where
  σ := ReplicaState Value others
  handler s request response s' := ∃ r, s.handleAt r request = (response, s')
  env s s' := ∃ r, s.refresh r = s'
  init := ⟨none, fun _ => none⟩

/-- PUT completes before GET starts. The GET sees absence. -/
def staleHistoryFor (value : Value) : History Value :=
  [.call 0 (.put value), .ret 0 .ack, .call 1 .get, .ret 1 (.value none)]

def staleHistory : History Unit := staleHistoryFor ()

end Silmaril.Servers.ObjectStore
