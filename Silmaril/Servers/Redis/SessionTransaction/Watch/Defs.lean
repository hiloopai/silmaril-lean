module

public import Silmaril.Servers.Redis.SessionTransaction.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.SessionTransaction.Watch

/-- The database is captured when WATCH runs. Later SELECTs leave it intact. -/
structure WatchedKey where
  db : Nat
  key : Key
  deriving DecidableEq, Repr

/-- A modification invalidates the listener and drops all of its registrations. -/
inductive Registration where
  | listening (keys : List WatchedKey)
  | dirty
  deriving DecidableEq, Repr

abbrev Registration.empty : Registration := .listening []

def Registration.add (registration : Registration) (key : WatchedKey) : Registration :=
  match registration with
  | .dirty => .dirty
  | .listening keys => if key ∈ keys then registration else .listening (key :: keys)

def Registration.notifyModified (registration : Registration) (key : WatchedKey) : Registration :=
  match registration with
  | .dirty => .dirty
  | .listening keys => if key ∈ keys then .dirty else registration

inductive Control where
  | watch | unwatch
  deriving DecidableEq, Repr

/-- Decoded dispatch. WATCH has at least one key and UNWATCH has no arguments.
Malformed WATCH and UNWATCH arrive as command-table rejections. -/
inductive Request where
  | transaction (request : SessionTransaction.Request Redis.Command)
  | watch (key : Key) (more : List Key)
  | unwatch (id : Nat)
  | wrongArity (control : Control)
  deriving DecidableEq, Repr

/-- The null EXEC reply is distinct from both EXECABORT and a successful empty array. -/
inductive Response where
  | transaction (reply : SessionTransaction.Response Redis.Reply)
  | watchInsideMulti
  | wrongArity (control : Control)
  | nullExec
  deriving DecidableEq, Repr

/-- UNWATCH shares the FIFO with the existing admitted entries. WATCH runs at dispatch. -/
inductive QueuedCommand where
  | transaction (command : SessionTransaction.Command Redis.Command)
  | unwatch
  deriving DecidableEq, Repr

abbrev Entry := Nat × QueuedCommand
abbrev Queue := Transaction.Dispatch.Queue Entry
abbrev DispatchRequest := Transaction.Dispatch.Request Entry SessionTransaction.Rejection

def liftEntry (entry : SessionTransaction.Entry Redis.Command) : Entry :=
  (entry.1, .transaction entry.2)

def liftQueue : Transaction.Dispatch.Queue (SessionTransaction.Entry Redis.Command) → Queue
  | .idle => .idle
  | .multi entries dirty => .multi (entries.map liftEntry) dirty

def liftRequest : SessionTransaction.Request Redis.Command → DispatchRequest
  | .command entry => .command (liftEntry entry)
  | .multi => .multi
  | .exec => .exec
  | .discard => .discard
  | .rejected reason => .rejected reason

/-- Fixed clients sharing the five-command stores and standalone session controls. -/
structure Server where
  session : Session.ServerState Store
  queues : Nat → Queue
  watches : Nat → Registration

def Server.ofSessionTransaction (server : SessionTransaction.Server Store Redis.Command) :
    Server :=
  ⟨server.session, fun client => liftQueue (server.queues client), fun _ => .empty⟩

abbrev Server.empty : Server := ofSessionTransaction SessionTransaction.Server.empty

def Server.setQueue (server : Server) (client : Nat) (queue : Queue) : Server :=
  { server with queues := fun id => if id = client then queue else server.queues id }

def Server.setWatch (server : Server) (client : Nat) (registration : Registration) : Server :=
  { server with watches := fun id => if id = client then registration else server.watches id }

/-- Apply one database-qualified modification signal to all listeners, including the
issuer if registered. External producers can call this boundary with a qualified key. -/
def Server.notifyModified (server : Server) (key : WatchedKey) : Server :=
  { server with watches := fun client => (server.watches client).notifyModified key }

/-- In the no-expiry core, plain SET always signals. DEL signals at the first
successful removal of each present key. List commands signal on successful execution. -/
def modifiedKeys (store : Store) (command : Redis.Command) (reply : Redis.Reply) : List Key :=
  match command, reply with
  | .set key _, .ok => [key]
  | .del key more, _ => ((key :: more).filter fun k => (store k).isSome).eraseDups
  | .lpush key .., .integer _ | .lpop key, .bulk _ => [key]
  | _, _ => []

/-- Signals use the database selected at this entry's execution and the store
before the entry. The handler reply distinguishes successful list operations. -/
def entryModifications (session : Session.ServerState Store) (client : Nat)
    (command : SessionTransaction.Command Redis.Command) (reply : SessionTransaction.Reply Redis.Reply) :
    List WatchedKey :=
  match command, reply with
  | .session (.data command), .session (.data reply) =>
    let db := (session.connections client).db
    match session.databases db with
    | some store => (modifiedKeys store command reply).map (WatchedKey.mk db)
    | none => []
  | _, _ => []

def Server.executeEntry (server : Server) (client : Nat) (command : QueuedCommand) :
    SessionTransaction.Reply Redis.Reply × Server :=
  match command with
  | .unwatch => (.session .ok, server.setWatch client .empty)
  | .transaction command =>
    let result := SessionTransaction.executeWith Redis.step client server.session command
    let keys := entryModifications server.session client command result.1
    (result.1, keys.foldl Server.notifyModified { server with session := result.2 })

abbrev Server.executeQueue (client : Nat) :=
  Redis.runSchedule (fun (server : Server) => server.executeEntry client)

/-- EXEC without MULTI and DISCARD without MULTI leave watches alone.
A command-table rejection of a known EXEC also ends its watch scope. -/
def closesWatchScope (queue : Queue) (request : DispatchRequest) : Bool :=
  match request, queue with
  | .exec, .multi .. | .discard, .multi .. => true
  | .rejected reason, _ => reason.aborts
  | _, _ => false

def Server.dispatchEntries (server : Server) (client : Nat) (request : DispatchRequest) :
    Response × Server :=
  let queue := server.queues client
  let start := if closesWatchScope queue request then server.setWatch client .empty else server
  match request, queue, server.watches client with
  | .exec, .multi _ false, .dirty => (.nullExec, start.setQueue client .idle)
  | .command _, .multi .., .dirty => (.transaction .queued, server)
  | _, _, _ =>
    let (reply, nextQueue, next) := Transaction.Dispatch.stepWith
      (fun s entry => s.executeEntry client entry.2)
      (fun s entries =>
        let result := executeQueue client s entries
        (result.1.map State.Op.resp, result.2))
      Rejection.aborts start queue request
    (.transaction reply, next.setQueue client nextQueue)

def Server.dispatch (server : Server) (client : Nat) (request : Request) : Response × Server :=
  match request with
  | .transaction request => server.dispatchEntries client (liftRequest request)
  | .unwatch id => server.dispatchEntries client (.command (id, .unwatch))
  | .wrongArity control =>
    (.wrongArity control, server.setQueue client (server.queues client).markDirty)
  | .watch key more =>
    match server.queues client with
    | .multi .. => (.watchInsideMulti, server)
    | .idle =>
      let db := (server.session.connections client).db
      let watch := (key :: more).foldl (fun r k => r.add ⟨db, k⟩) (server.watches client)
      (.transaction .ok, server.setWatch client watch)

abbrev Server.run :=
  Redis.runSchedule fun (server : Server) (client, request) => server.dispatch client request

end Silmaril.Servers.Redis.SessionTransaction.Watch

end
