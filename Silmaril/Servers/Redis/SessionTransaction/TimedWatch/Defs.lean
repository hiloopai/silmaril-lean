module

public import Silmaril.Servers.Redis.SessionTransaction.Watch.Defs
public import Silmaril.Servers.Redis.TimedSession.Defs
import Batteries.Data.Except

@[expose] public section

namespace Silmaril.Servers.Redis.SessionTransaction.TimedWatch

/-! Decoded standalone primary with fixed clients. The supplied schedule orders
commands, clock readings and single-key active expiry attempts. -/

open Watch (WatchedKey Registration Control)
open Lifetime (Millis Database)

inductive Request where
  | transaction (request : SessionTransaction.Request Lifetime.Expiry.Command)
  | watch (key : Key) (more : List Key)
  | unwatch (id : Nat)
  | wrongArity (control : Control)
  deriving DecidableEq, Repr

inductive Response where
  | transaction (reply : SessionTransaction.Response Lifetime.Expiry.Reply)
  | watchInsideMulti
  | wrongArity (control : Control)
  | nullExec
  deriving DecidableEq, Repr

inductive QueuedCommand where
  | transaction (command : SessionTransaction.Command Lifetime.Expiry.Command)
  | unwatch
  deriving DecidableEq, Repr

abbrev Entry := Nat × QueuedCommand
abbrev Queue := Transaction.Dispatch.Queue Entry
abbrev DispatchRequest := Transaction.Dispatch.Request Entry SessionTransaction.Rejection

def liftRequest : SessionTransaction.Request Lifetime.Expiry.Command → DispatchRequest
  | .command (id, command) => .command (id, .transaction command)
  | .multi => .multi
  | .exec => .exec
  | .discard => .discard
  | .rejected reason => .rejected reason

/-- Retained entries are tested without a lookup that could remove them. -/
def expired (db : Option Database) (check : Lifetime.ExpiryCheck) (key : Key) : Bool :=
  db.any fun data => (data.entries key).any (·.expired check data.now)

/-- The stale subset records which qualified keys were already expired at their
first WATCH. Removing one of those retained entries clears its stale flag. -/
structure Listener where
  registration : Registration := .empty
  stale : List WatchedKey := []
  deriving DecidableEq, Repr

def Listener.add (listener : Listener) (key : WatchedKey) (stale : Bool) : Listener :=
  match listener.registration with
  | .dirty => listener
  | .listening keys =>
    if key ∈ keys then listener
    else ⟨listener.registration.add key, if stale then key :: listener.stale else listener.stale⟩

inductive EffectKind where
  | passiveExpiry | activeExpiry | coreWrite | deadlineSet | deadlineDelete | persist
  deriving DecidableEq, Repr

structure Effect where
  key : WatchedKey
  kind : EffectKind
  deriving DecidableEq, Repr

/-- Both cleanup paths share Redis's post-removal watch notification.
A successful mutation sends a signal even when it leaves the entry equal. -/
def Listener.notifyModified (listener : Listener) (effect : Effect) : Listener :=
  let key := effect.key
  let cleanup := effect.kind == .passiveExpiry || effect.kind == .activeExpiry
  if cleanup && listener.stale.contains key then { listener with stale := listener.stale.erase key }
  else
    match listener.registration.notifyModified key with
    | .dirty => ⟨.dirty, []⟩
    | .listening keys => ⟨.listening keys, listener.stale⟩

structure Server where
  timed : TimedSession.Server
  queues : Nat → Queue
  watches : Nat → Listener

def Server.ofTimedSession (timed : TimedSession.Server) : Server :=
  ⟨timed, fun _ => .idle, fun _ => {}⟩

def Server.setQueue (server : Server) (client : Nat) (queue : Queue) : Server :=
  { server with queues := fun id => if id = client then queue else server.queues id }

def Server.setWatch (server : Server) (client : Nat) (listener : Listener) : Server :=
  { server with watches := fun id => if id = client then listener else server.watches id }

/-- All effects reach listeners at the DB/key notification boundary. -/
def Server.notifyModified (server : Server) (effect : Effect) : Server :=
  { server with watches := fun client => (server.watches client).notifyModified effect }

def newlyExpired (timed : TimedSession.Server) (listener : Listener) : Bool :=
  match listener.registration with
  | .dirty => false
  | .listening keys =>
    keys.any fun key =>
      !(listener.stale.contains key) && expired (timed.database key.db) .lookup key.key

/-- Abstract effects at the WATCH boundary. Client keyspace Pub/Sub, tracking,
statistics and propagation are outside these observations. -/
def coreReply : Lifetime.Reply → Option Redis.Reply
  | .ok => some .ok
  | .null => some .null
  | .bulk data => some (.bulk data)
  | .integer n => some (.integer n.toNat)
  | .error .wrongType => some (.error .wrongType)
  | _ => none

/-- Core commands perform passive lookup even if their write has no effect.
DEL can both remove expired keys and explicitly delete live keys. The lists
record cleanup and command signals in their respective key order. -/
def coreEffects (db : Nat) (before : Database) (cmd : Redis.Command) (reply : Lifetime.Reply) :
    List Effect :=
  let cleanup := ((Lifetime.coreKeys cmd).filter (expired (some before) .lookup)).eraseDups
  let writes := (coreReply reply).map (Watch.modifiedKeys before.logicalStore cmd) |>.getD []
  cleanup.map (fun key => ⟨⟨db, key⟩, .passiveExpiry⟩) ++
    writes.map (fun key => ⟨⟨db, key⟩, .coreWrite⟩)

/-- A non-core handler cannot recreate an expired key. A retained stale entry
that disappeared was passively removed, including on a zero PERSIST or setter
reply. Malformed setters can return before lookup and leave the entry retained. -/
def expiryEffects (db : Nat) (before after : Database) (cmd : Lifetime.Expiry.Command) (reply : Lifetime.Expiry.Reply) :
    List Effect :=
  let writeSucceeded := match reply with
    | .ok (.integer n) => n == 1
    | _ => false
  let forKey key (success : List Effect) :=
    if expired (some before) .lookup key && (after.entries key).isNone then
      [⟨⟨db, key⟩, .passiveExpiry⟩]
    else success
  match cmd, reply with
  | .core cmd, .ok reply => coreEffects db before cmd reply
  | .setExpiry _ key .., _ =>
    forKey key (if writeSucceeded then
      [⟨⟨db, key⟩, if (after.entries key).isSome then .deadlineSet else .deadlineDelete⟩]
      else [])
  | .persist key, _ =>
    forKey key (if writeSucceeded then [⟨⟨db, key⟩, .persist⟩] else [])
  | .query _ key, _ => forKey key []
  | _, _ => []

def entryEffects (before after : TimedSession.Server) (client : Nat)
    (cmd : Session.Command Lifetime.Expiry.Command) (reply : Session.Reply Lifetime.Expiry.Reply) : List Effect :=
  match cmd, reply with
  | .data cmd, .data reply =>
    let db := (before.session.connections client).db
    match before.database db, after.database db with
    | some before, some after => expiryEffects db before after cmd reply
    | _, _ => []
  | _, _ => []

abbrev EntryResult := SessionTransaction.Reply Lifetime.Expiry.Reply × List Effect

def Server.executeEntry (server : Server) (client : Nat) : QueuedCommand → EntryResult × Server
  | .unwatch => ((.session .ok, []), server.setWatch client {})
  | .transaction (.handlerError reason) => ((.handlerError reason, []), server)
  | .transaction (.session cmd) =>
    let (reply, timed) := server.timed.command ⟨client, cmd⟩
    let effects := entryEffects server.timed timed client cmd reply
    ((.session reply, effects), effects.foldl Server.notifyModified { server with timed })

/-- Each FIFO entry inherits the EXEC snapshot. Entries can change the selected
DB for the entries after them. -/
abbrev Server.executeQueue (client : Nat) :=
  Redis.runSchedule (fun (server : Server) => server.executeEntry client)

def closesWatchScope (queue : Queue) (request : DispatchRequest) : Bool :=
  match request, queue with
  | .exec, .multi .. | .discard, .multi .. => true
  | .rejected reason, _ => reason.aborts
  | _, _ => false

def observed : Transaction.Dispatch.Response EntryResult Rejection → Response × List Effect
  | .ok => (.transaction .ok, [])
  | .queued => (.transaction .queued, [])
  | .error reason => (.transaction (.error reason), [])
  | .immediate entry => (.transaction (.immediate entry.1), entry.2)
  | .exec entries => (.transaction (.exec (entries.map Prod.fst)), entries.flatMap Prod.snd)

def Server.dispatchEntries (server : Server) (client : Nat) (request : DispatchRequest) :
    (Response × List Effect) × Server :=
  let queue := server.queues client
  let listener := server.watches client
  let start := if closesWatchScope queue request then server.setWatch client {} else server
  match request, queue, listener.registration with
  | .exec, .multi _ false, .dirty => ((.nullExec, []), start.setQueue client .idle)
  | .exec, .multi _ false, .listening _ =>
    if newlyExpired server.timed listener then
      ((.nullExec, []), start.setQueue client .idle)
    else dispatch start queue
  | .command _, .multi .., .dirty => ((.transaction .queued, []), server)
  | _, _, _ => dispatch start queue
where
  dispatch start queue :=
    let (reply, nextQueue, next) := Transaction.Dispatch.stepWith
      (fun s entry => s.executeEntry client entry.2)
      (fun s entries =>
        let result := executeQueue client s entries
        (result.1.map State.Op.resp, result.2))
      Rejection.aborts start queue request
    (observed reply, next.setQueue client nextQueue)

def Server.dispatch (server : Server) (client : Nat) (request : Request) :
    (Response × List Effect) × Server :=
  match request with
  | .transaction request => server.dispatchEntries client (liftRequest request)
  | .unwatch id => server.dispatchEntries client (.command (id, .unwatch))
  | .wrongArity control =>
    ((.wrongArity control, []), server.setQueue client (server.queues client).markDirty)
  | .watch key more =>
    match server.queues client with
    | .multi .. => ((.watchInsideMulti, []), server)
    | .idle =>
      let db := (server.timed.session.connections client).db
      let data := server.timed.database db
      let listener := (key :: more).foldl (fun r k => r.add ⟨db, k⟩ (expired data .lookup k))
        (server.watches client)
      ((.transaction .ok, []), server.setWatch client listener)

def Server.sweep (server : Server) (db : Nat) (key : Key) : List Effect × Server :=
  if expired (server.timed.database db) .active key then
    let effect : Effect := ⟨⟨db, key⟩, .activeExpiry⟩
    ([effect], { server with timed := server.timed.sweep db key }.notifyModified effect)
  else ([], server)

inductive Event where
  | request (client : Nat) (request : Request)
  | advance (now : Millis)
  | sweep (db : Nat) (key : Key)
  deriving DecidableEq, Repr

abbrev Observation := Option Response × List Effect

def step (s : Server) : Event → Observation × Server
  | .request client req =>
    let result := s.dispatch client req
    ((some result.1.1, result.1.2), result.2)
  | .advance now => ((none, []), { s with timed := s.timed.advance now })
  | .sweep db key =>
    let (effects, next) := s.sweep db key
    ((none, effects), next)

abbrev run := Redis.runSchedule step

/-! Embeddings for the deadline-free and transaction-free fragments. -/

def ofCoreSession : Session.Command Redis.Command → Session.Command Lifetime.Expiry.Command
  | .select index => .select index
  | .ping message => .ping message
  | .echo message => .echo message
  | .data cmd => .data (.core cmd)

def ofCoreEntry : Watch.QueuedCommand → QueuedCommand
  | .transaction (.session cmd) => .transaction (.session (ofCoreSession cmd))
  | .transaction (.handlerError error) => .transaction (.handlerError error)
  | .unwatch => .unwatch

def ofWatchEntry (entry : Watch.Entry) : Entry :=
  (entry.1, ofCoreEntry entry.2)

def ofWatchQueue : Watch.Queue → Queue
  | .idle => .idle
  | .multi entries dirty => .multi (entries.map ofWatchEntry) dirty

def ofWatchDispatch : Watch.DispatchRequest → DispatchRequest
  | .command entry => .command (ofWatchEntry entry)
  | .multi => .multi
  | .exec => .exec
  | .discard => .discard
  | .rejected reason => .rejected reason

def ofCoreTransaction : SessionTransaction.Request Redis.Command →
    SessionTransaction.Request Lifetime.Expiry.Command
  | .command (id, .session cmd) => .command (id, .session (ofCoreSession cmd))
  | .command (id, .handlerError error) => .command (id, .handlerError error)
  | .multi => .multi
  | .exec => .exec
  | .discard => .discard
  | .rejected reason => .rejected reason

def ofWatchRequest : Watch.Request → Request
  | .watch key more => .watch key more
  | .unwatch id => .unwatch id
  | .wrongArity control => .wrongArity control
  | .transaction req => .transaction (ofCoreTransaction req)

def ofCoreReply : SessionTransaction.Reply Redis.Reply → SessionTransaction.Reply Lifetime.Expiry.Reply
  | .session reply => .session (TimedSession.liftReply reply)
  | .handlerError error => .handlerError error

def ofWatchResponse : Watch.Response → Response
  | .watchInsideMulti => .watchInsideMulti
  | .wrongArity control => .wrongArity control
  | .nullExec => .nullExec
  | .transaction .ok => .transaction .ok
  | .transaction .queued => .transaction .queued
  | .transaction (.error error) => .transaction (.error error)
  | .transaction (.immediate reply) => .transaction (.immediate (ofCoreReply reply))
  | .transaction (.exec replies) => .transaction (.exec (replies.map ofCoreReply))

def Server.ofWatch (now : Millis) (server : Watch.Server) : Server :=
  ⟨TimedSession.Server.ofSession now server.session,
    fun client => ofWatchQueue (server.queues client),
    fun client => ⟨server.watches client, []⟩⟩

def ofTimedEvent (id : Nat) : TimedSession.Event → Event
  | .request ⟨client, cmd⟩ => .request client (.transaction (.command (id, .session cmd)))
  | .advance now => .advance now
  | .sweep db key => .sweep db key

def ofTimedReply (reply : TimedSession.Reply) : Response :=
  .transaction (.immediate (.session reply))

end Silmaril.Servers.Redis.SessionTransaction.TimedWatch
