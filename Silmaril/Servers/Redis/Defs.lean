module

public import Silmaril.Servers.Redis.Syntax.Defs
public import Silmaril.Servers.State.Defs
public import Silmaril.Semantics.Relational.Query.Defs
public import Mathlib.Data.Set.Lattice.Order

@[expose] public section

namespace Silmaril.Servers.Redis

open Silmaril.Relational

inductive Value where
  | string (bytes : Bytes)
  /-- The head is the leftmost element. A stored list always has an element. -/
  | list (head : Bytes) (tail : List Bytes)
  deriving DecidableEq, Repr

/-- A typed partial map in one logical database. -/
abbrev Store := Key → Option Value

def Store.empty : Store := fun _ => none

def Store.write (store : Store) (key : Key) (value : Option Value) : Store :=
  fun k => if k = key then value else store k

inductive ExecutionError where
  | wrongType
  deriving DecidableEq, Repr

inductive Reply where
  | ok
  | null
  | bulk (bytes : Bytes)
  | integer (value : Nat)
  | error (reason : ExecutionError)
  deriving DecidableEq, Repr

/-- Each successful removal increments the count once, even if the key occurs again. -/
def deleteKeys (store : Store) (keys : List Key) : Nat × Store :=
  keys.foldl (fun (count, current) key =>
    if (current key).isSome then (count + 1, current.write key none)
    else (count, current)) (0, store)

/-- One atomic command in the single-server, no-expiry profile. -/
def step (store : Store) : Command → Reply × Store
  | .get key =>
    match store key with
    | none => (.null, store)
    | some (.string value) => (.bulk value, store)
    | some (.list ..) => (.error .wrongType, store)
  | .set key value => (.ok, store.write key (some (.string value)))
  | .del key more =>
    let (count, next) := deleteKeys store (key :: more)
    (.integer count, next)
  | .lpush key value more =>
    let push (tail : List Bytes) :=
      let (head, tail) := more.foldl (fun (head, tail) next => (next, head :: tail)) (value, tail)
      (.integer (tail.length + 1), store.write key (some (.list head tail)))
    match store key with
    | none => push []
    | some (.list head tail) => push (head :: tail)
    | some (.string _) => (.error .wrongType, store)
  | .lpop key =>
    match store key with
    | none => (.null, store)
    | some (.string _) => (.error .wrongType, store)
    | some (.list head []) => (.bulk head, store.write key none)
    | some (.list head (next :: tail)) => (.bulk head, store.write key (some (.list next tail)))

def atomic : State.Atomic Store Command Reply := State.Atomic.ofFun step

/-- The executed operations in server order, with occurrence identities, and the final store. -/
abbrev Observation := List (State.Op Command Reply) × Store

/-- Execute a schedule of identified requests with a deterministic handler. -/
def runSchedule {S Req Resp : Type} (handle : S → Req → Resp × S) :
    S → List (Nat × Req) → List (State.Op Req Resp) × S
  | store, [] => ([], store)
  | store, (id, command) :: rest =>
    let (reply, next) := handle store command
    let (log, final) := runSchedule handle next rest
    (⟨id, command, reply⟩ :: log, final)

abbrev run := runSchedule step

/-- The possible observations at each initial store and input, with the pointwise lattice. -/
abbrev Outcomes (Input Result : Type) := QueryRel Store Input Result

/-- Sequential input positions supply the occurrence identifiers. -/
def sequential : Outcomes (List Command) Observation :=
  QueryRel.ofTotal fun store commands =>
    run store (commands.zipIdx.map fun (command, id) => (id, command))

/-- Forget the replies and server order by taking the direct image on ending stores. -/
def endings {Input : Type} (sem : Outcomes Input Observation) : Outcomes Input Store :=
  sem.observe Prod.snd

/-! ## Completed concurrent histories -/

/-- Invocation and response positions refer to a common event order.
The response value is an observation of execution. -/
structure Invocation (Req : Type := Command) where
  id : Nat
  client : Nat
  command : Req
  invoked : Nat
  returned : Nat
  deriving DecidableEq, Repr

/-- The enumeration of a completed history is arbitrary. IDs and event positions are unique. -/
abbrev History (Req : Type := Command) := List (Invocation Req)

def History.Valid {Req : Type} (history : History Req) : Prop :=
  (history.map Invocation.id).Nodup ∧
  (history.flatMap fun request => [request.invoked, request.returned]).Nodup ∧
  ∀ request ∈ history, request.invoked < request.returned

/-- Preserve real time between nonoverlapping commands and invocation order on each client,
including when that client pipelines commands. -/
def Invocation.Precedes (earlier later : Invocation) : Prop :=
  earlier.returned < later.invoked ∨
  earlier.client = later.client ∧ earlier.invoked < later.invoked

/-- Execute each occurrence exactly once, with no inversion of required precedence. -/
def Linearization (history order : History) : Prop :=
  history.Valid ∧ order.Perm history ∧ order.Pairwise (fun first second => ¬ second.Precedes first)

def concurrent : Outcomes History Observation :=
  fun store history outcome => ∃ order, Linearization history order ∧
    run store (order.map fun request => (request.id, request.command)) = outcome

/-! ## Feature subsets -/

/-- Features select command names. Argument-sensitive fragments can use an input predicate. -/
abbrev Features := Set CommandName

def stringKV : Features := {name | name = .get ∨ name = .set ∨ name = .del}

def lists : Features := {name | name = .lpush ∨ name = .lpop}

/-- Inputs outside the fragment contribute the empty outcome set. -/
def restrict {Input Result : Type} (allowed : Input → Prop) (sem : Outcomes Input Result) :
    Outcomes Input Result := fun store input result => allowed input ∧ sem store input result

def sequentialFragment (features : Features) : Outcomes (List Command) Observation :=
  restrict (fun commands => ∀ command ∈ commands, command.name ∈ features) sequential

def concurrentFragment (features : Features) : Outcomes History Observation :=
  restrict (fun history => ∀ request ∈ history, request.command.name ∈ features) concurrent

end Silmaril.Servers.Redis

end
