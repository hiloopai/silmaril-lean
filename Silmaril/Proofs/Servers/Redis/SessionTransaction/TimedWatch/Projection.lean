module

public import Silmaril.Servers.Redis.SessionTransaction.TimedWatch.Defs
import Silmaril.Servers.Redis.TimedSession.Thms
import Silmaril.Servers.Redis.Lifetime.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.SessionTransaction.TimedWatch

open Silmaril.Servers Silmaril.Servers.Redis
open Silmaril.Servers.Redis.SessionTransaction.TimedWatch

@[simp] private theorem expired_ofStore (now : Lifetime.Millis) (store : Store)
    (check : Lifetime.ExpiryCheck) (key : Key) :
    expired (some (Lifetime.Database.ofStore now store)) check key = false := by
  cases h : store key <;>
    simp [expired, Lifetime.Database.ofStore, Lifetime.Entry.expired, h]

@[simp] private theorem expired_ofSession (now : Lifetime.Millis) (s : Session.ServerState Store)
    (db : Nat) (check : Lifetime.ExpiryCheck) (key : Key) :
    expired ((TimedSession.Server.ofSession now s).database db) check key = false := by
  cases h : s.databases db with
  | none => simp [expired, TimedSession.Server.database, TimedSession.Server.ofSession, h]
  | some store =>
    have data : (TimedSession.Server.ofSession now s).database db =
        some (Lifetime.Database.ofStore now store) := by
      simp only [TimedSession.Server.database, TimedSession.Server.ofSession, h, Option.map_some]
      rfl
    rw [data, expired_ofStore]

@[simp] private theorem newlyExpired_ofWatch (now : Lifetime.Millis) (s : SessionTransaction.Watch.Server)
    (client : Nat) : newlyExpired (Server.ofWatch now s).timed (Server.ofWatch now s |>.watches client)
      = false := by
  simp only [Server.ofWatch, newlyExpired]
  cases s.watches client <;> simp

private theorem coreReply_ofCore (reply : Redis.Reply) :
    coreReply (Lifetime.Reply.ofCore reply) = some reply := by
  cases reply <;> rfl

private theorem coreEffects_ofStore (now : Lifetime.Millis) (store : Store) (db : Nat)
    (cmd : Redis.Command) (reply : Redis.Reply) :
    coreEffects db (Lifetime.Database.ofStore now store) cmd (Lifetime.Reply.ofCore reply) =
      (SessionTransaction.Watch.modifiedKeys store cmd reply).map (fun key => ⟨⟨db, key⟩, .coreWrite⟩) := by
  have cleanup : (Lifetime.coreKeys cmd).filter
      (expired (some (Lifetime.Database.ofStore now store)) .lookup) = [] := by
    rw [List.filter_eq_nil_iff]
    exact fun key _ => by simp
  simp [coreEffects, cleanup, coreReply_ofCore, Lifetime.logicalStore_ofStore]

@[simp] private theorem ofWatch_queue (now : Lifetime.Millis) (s : SessionTransaction.Watch.Server)
    (client : Nat) : (Server.ofWatch now s).queues client = ofWatchQueue (s.queues client) := rfl

@[simp] private theorem ofWatch_listener (now : Lifetime.Millis) (s : SessionTransaction.Watch.Server)
    (client : Nat) : (Server.ofWatch now s).watches client = ⟨s.watches client, []⟩ := rfl

@[simp] private theorem ofWatch_timed (now : Lifetime.Millis) (s : SessionTransaction.Watch.Server) :
    (Server.ofWatch now s).timed = TimedSession.Server.ofSession now s.session := rfl

private theorem setQueue_ofWatch (now : Lifetime.Millis) (s : SessionTransaction.Watch.Server)
    (client : Nat) (queue : SessionTransaction.Watch.Queue) :
    (Server.ofWatch now s).setQueue client (ofWatchQueue queue) =
      Server.ofWatch now (s.setQueue client queue) := by
  unfold Server.ofWatch Server.setQueue SessionTransaction.Watch.Server.setQueue
  congr 1
  funext id
  by_cases h : id = client <;> simp [h]

@[simp] private theorem setQueue_idle_ofWatch (now : Lifetime.Millis)
    (s : SessionTransaction.Watch.Server) (client : Nat) :
    (Server.ofWatch now s).setQueue client .idle = Server.ofWatch now (s.setQueue client .idle) :=
  setQueue_ofWatch now s client .idle

@[simp] private theorem setQueue_multi_ofWatch (now : Lifetime.Millis)
    (s : SessionTransaction.Watch.Server) (client : Nat) (entries : List SessionTransaction.Watch.Entry)
    (dirty : Bool) :
    (Server.ofWatch now s).setQueue client (.multi (entries.map ofWatchEntry) dirty) =
      Server.ofWatch now (s.setQueue client (.multi entries dirty)) :=
  setQueue_ofWatch now s client (.multi entries dirty)

@[simp] private theorem setQueue_emptyMulti_ofWatch (now : Lifetime.Millis)
    (s : SessionTransaction.Watch.Server) (client : Nat) :
    (Server.ofWatch now s).setQueue client (.multi [] false) =
      Server.ofWatch now (s.setQueue client (.multi [] false)) :=
  setQueue_multi_ofWatch now s client [] false

@[simp] private theorem setQueue_cons_ofWatch (now : Lifetime.Millis)
    (s : SessionTransaction.Watch.Server) (client : Nat) (entry : SessionTransaction.Watch.Entry)
    (entries : List SessionTransaction.Watch.Entry) :
    (Server.ofWatch now s).setQueue client (.multi (ofWatchEntry entry :: entries.map ofWatchEntry) false) =
      Server.ofWatch now (s.setQueue client (.multi (entry :: entries) false)) :=
  setQueue_multi_ofWatch now s client (entry :: entries) false

private theorem setWatch_ofWatch (now : Lifetime.Millis) (s : SessionTransaction.Watch.Server)
    (client : Nat) (registration : SessionTransaction.Watch.Registration) :
    (Server.ofWatch now s).setWatch client ⟨registration, []⟩ =
      Server.ofWatch now (s.setWatch client registration) := by
  unfold Server.ofWatch Server.setWatch SessionTransaction.Watch.Server.setWatch
  congr 1
  funext id
  by_cases h : id = client <;> simp [h]

@[simp] private theorem clear_ofWatch (now : Lifetime.Millis)
    (s : SessionTransaction.Watch.Server) (client : Nat) :
    (Server.ofWatch now s).setWatch client {} = Server.ofWatch now (s.setWatch client .empty) :=
  setWatch_ofWatch now s client .empty

private theorem notify_ofWatch (now : Lifetime.Millis) (s : SessionTransaction.Watch.Server) (key : SessionTransaction.Watch.WatchedKey) :
    (Server.ofWatch now s).notifyModified ⟨key, .coreWrite⟩ =
      Server.ofWatch now (s.notifyModified key) := by
  unfold Server.ofWatch Server.notifyModified SessionTransaction.Watch.Server.notifyModified
  congr 1
  funext id
  simp only [Listener.notifyModified]
  cases (s.watches id).notifyModified key <;> rfl

private theorem fold_notify_ofWatch (now : Lifetime.Millis) (s : SessionTransaction.Watch.Server)
    (keys : List SessionTransaction.Watch.WatchedKey) :
    (keys.map (fun key => (⟨key, .coreWrite⟩ : Effect))).foldl Server.notifyModified
      (Server.ofWatch now s) =
      Server.ofWatch now (keys.foldl SessionTransaction.Watch.Server.notifyModified s) := by
  induction keys generalizing s with
  | nil => rfl
  | cons key rest ih =>
    simpa only [List.map_cons, List.foldl_cons, notify_ofWatch] using ih (s.notifyModified key)

private theorem entryEffects_ofSession (now : Lifetime.Millis)
    (s : Session.ServerState Store) (client : Nat) (cmd : Session.Command Redis.Command) :
    let result := Session.step s ⟨client, cmd⟩
    entryEffects (.ofSession now s) (.ofSession now result.2) client (ofCoreSession cmd)
      (TimedSession.liftReply result.1) =
      (SessionTransaction.Watch.entryModifications s client (.session cmd) (.session result.1)).map
        (fun key => ⟨key, .coreWrite⟩) := by
  cases cmd with
  | select | echo => rfl
  | ping message => cases message <;> rfl
  | data cmd =>
    cases h : s.databases (s.connections client).db with
    | none => simp [Session.stepWith, h, entryEffects, ofCoreSession, TimedSession.liftReply,
        SessionTransaction.Watch.entryModifications]
    | some store =>
      simp [Session.stepWith, h, entryEffects, ofCoreSession, TimedSession.liftReply,
        SessionTransaction.Watch.entryModifications, TimedSession.Server.ofSession, TimedSession.Server.database,
        Session.ServerState.write, expiryEffects, List.map_map]
      exact coreEffects_ofStore now store _ cmd _

private theorem executeEntry_ofWatch (now : Lifetime.Millis) (s : SessionTransaction.Watch.Server) (client : Nat)
    (cmd : SessionTransaction.Watch.QueuedCommand) :
    let result := (Server.ofWatch now s).executeEntry client (ofCoreEntry cmd)
    let expected := s.executeEntry client cmd
    (result.1.1, result.2) = (ofCoreReply expected.1, Server.ofWatch now expected.2) := by
  cases cmd with
  | unwatch =>
    change (_, (Server.ofWatch now s).setWatch client {}) = (_, Server.ofWatch now (s.setWatch client .empty))
    rw [setWatch_ofWatch]
    rfl
  | transaction cmd =>
    cases cmd with
    | handlerError => rfl
    | session cmd =>
      have lift := TimedSession.command_ofSession now s.session
        ⟨client, ofCoreSession cmd⟩ ⟨client, cmd⟩ (by cases cmd <;> rfl)
      simp only [ofCoreEntry, Server.executeEntry]
      change (let (reply, timed) :=
          (TimedSession.Server.ofSession now s.session).command ⟨client, ofCoreSession cmd⟩
        ((SessionTransaction.Reply.session reply),
          (entryEffects (TimedSession.Server.ofSession now s.session) timed client
            (ofCoreSession cmd) reply).foldl Server.notifyModified { Server.ofWatch now s with timed })) = _
      rw [lift]
      dsimp only
      rw [entryEffects_ofSession]
      simp only [SessionTransaction.Watch.Server.executeEntry, SessionTransaction.executeWith, ofCoreReply]
      exact congrArg (Prod.mk (SessionTransaction.Reply.session
        (TimedSession.liftReply (Session.step s.session ⟨client, cmd⟩).1)))
        (fold_notify_ofWatch now { s with session := (Session.step s.session ⟨client, cmd⟩).2 } _)

private theorem executeQueue_ofWatch (now : Lifetime.Millis) (s : SessionTransaction.Watch.Server) (client : Nat)
    (entries : List SessionTransaction.Watch.Entry) :
    let (log, next) := Server.executeQueue client (Server.ofWatch now s) (entries.map ofWatchEntry)
    let (expected, final) := SessionTransaction.Watch.Server.executeQueue client s entries
    (log.map (fun op => op.resp.1), next) =
      (expected.map (fun op => ofCoreReply op.resp), Server.ofWatch now final) := by
  induction entries generalizing s with
  | nil => rfl
  | cons entry rest ih =>
    have ⟨reply, next⟩ := Prod.mk.inj (executeEntry_ofWatch now s client entry.2)
    simp only [List.map_cons, Redis.runSchedule, ofWatchEntry, reply, next]
    exact congrArg (fun (pair : List (SessionTransaction.Reply Lifetime.Expiry.Reply) × Server) =>
      (ofCoreReply (s.executeEntry client entry.2).1 :: pair.1, pair.2))
      (ih (s.executeEntry client entry.2).2)

private theorem dispatchEntries_ofWatch (now : Lifetime.Millis) (s : SessionTransaction.Watch.Server) (client : Nat)
    (req : SessionTransaction.Watch.DispatchRequest) :
    let (obs, next) := (Server.ofWatch now s).dispatchEntries client (ofWatchDispatch req)
    let (reply, final) := s.dispatchEntries client req
    (obs.1, next) = (ofWatchResponse reply, Server.ofWatch now final) := by
  have entry (s : SessionTransaction.Watch.Server) (entry : SessionTransaction.Watch.Entry) :=
    Prod.mk.inj (executeEntry_ofWatch now s client entry.2)
  cases h : s.queues client with
  | idle =>
    cases req <;> cases w : s.watches client <;>
      simp [Server.dispatchEntries, SessionTransaction.Watch.Server.dispatchEntries, ofWatchDispatch,
        ofWatchQueue, h, w, closesWatchScope, SessionTransaction.Watch.closesWatchScope,
        Server.dispatchEntries.dispatch, Transaction.Dispatch.stepWith, observed,
        ofWatchResponse, ofWatchEntry, (entry s _).1, (entry s _).2]
    case rejected.listening reason _ =>
      by_cases aborts : reason.aborts = true <;> simp_all [Transaction.Dispatch.Queue.markDirty]
    case rejected.dirty reason =>
      by_cases aborts : reason.aborts = true <;> simp_all [Transaction.Dispatch.Queue.markDirty]
  | multi entries dirty =>
    have ⟨replies, next⟩ := Prod.mk.inj
      (executeQueue_ofWatch now (s.setWatch client .empty) client entries.reverse)
    cases dirty <;> cases req <;> cases w : s.watches client <;>
      simp [Server.dispatchEntries, SessionTransaction.Watch.Server.dispatchEntries, ofWatchDispatch,
        ofWatchQueue, h, w, closesWatchScope, SessionTransaction.Watch.closesWatchScope,
        Server.dispatchEntries.dispatch, Transaction.Dispatch.stepWith, observed, ofWatchResponse,
        ← List.map_reverse, List.map_map, newlyExpired]
    case false.exec.listening =>
      refine ⟨replies, ?_⟩
      simp only [Server.executeQueue, SessionTransaction.Watch.Server.executeQueue,
        next, setQueue_idle_ofWatch]
    case false.rejected.listening reason _ =>
      by_cases aborts : reason.aborts = true <;> simp_all [Transaction.Dispatch.Queue.markDirty]
    case false.rejected.dirty reason =>
      by_cases aborts : reason.aborts = true <;> simp_all [Transaction.Dispatch.Queue.markDirty]
    case true.rejected.listening reason _ =>
      by_cases aborts : reason.aborts = true <;> simp_all [Transaction.Dispatch.Queue.markDirty]
    case true.rejected.dirty reason =>
      by_cases aborts : reason.aborts = true <;> simp_all [Transaction.Dispatch.Queue.markDirty]

private theorem liftRequest_ofCore (req : SessionTransaction.Request Redis.Command) :
    liftRequest (ofCoreTransaction req) = ofWatchDispatch (SessionTransaction.Watch.liftRequest req) := by
  cases req with
  | command entry =>
    rcases entry with ⟨id, cmd⟩
    cases cmd <;> rfl
  | multi | exec | discard | rejected => rfl

private theorem fold_add_ofWatch (db : Nat) (keys : List Key) (reg : SessionTransaction.Watch.Registration) :
    keys.foldl (fun (r : Listener) k => r.add ⟨db, k⟩ false) ⟨reg, []⟩ =
      ⟨keys.foldl (fun r k => r.add ⟨db, k⟩) reg, []⟩ := by
  induction keys generalizing reg with
  | nil => rfl
  | cons key rest ih =>
    have add : Listener.add ⟨reg, []⟩ ⟨db, key⟩ false = ⟨reg.add ⟨db, key⟩, []⟩ := by
      cases reg <;> simp [Listener.add, SessionTransaction.Watch.Registration.add]
    simpa only [List.foldl_cons, add] using ih (reg.add ⟨db, key⟩)

@[simp] private theorem connections_ofSession (now : Lifetime.Millis) (s : Session.ServerState Store) :
    (TimedSession.Server.ofSession now s).session.connections = s.connections := rfl

theorem dispatch_no_expiry (now : Lifetime.Millis) (s : SessionTransaction.Watch.Server) (client : Nat)
    (req : SessionTransaction.Watch.Request) :
    let result := (Server.ofWatch now s).dispatch client (ofWatchRequest req)
    let expected := s.dispatch client req
    (result.1.1, result.2) = (ofWatchResponse expected.1, Server.ofWatch now expected.2) := by
  cases req with
  | transaction req =>
    simpa [Server.dispatch, ofWatchRequest, SessionTransaction.Watch.Server.dispatch, liftRequest_ofCore] using
      dispatchEntries_ofWatch now s client (SessionTransaction.Watch.liftRequest req)
  | unwatch id =>
    exact dispatchEntries_ofWatch now s client (.command (id, .unwatch))
  | wrongArity control =>
    cases h : s.queues client <;>
      simp [Server.dispatch, SessionTransaction.Watch.Server.dispatch, ofWatchRequest, ofWatchResponse,
        h, ofWatchQueue, Transaction.Dispatch.Queue.markDirty]
  | watch key more =>
    cases h : s.queues client <;>
      simp [Server.dispatch, SessionTransaction.Watch.Server.dispatch, ofWatchRequest, ofWatchResponse,
        h, ofWatchQueue, fold_add_ofWatch, -List.foldl_cons]
    exact setWatch_ofWatch now s client _

theorem run_no_expiry (now : Lifetime.Millis) (s : SessionTransaction.Watch.Server)
    (schedule : List (Nat × (Nat × SessionTransaction.Watch.Request))) :
    let (log, next) := run (Server.ofWatch now s)
      (schedule.map fun (id, client, req) => (id, .request client (ofWatchRequest req)))
    let (expected, final) := s.run schedule
    (log.map (fun op => (op.id, op.resp.1)), next) =
      (expected.map (fun op => (op.id, some (ofWatchResponse op.resp))), Server.ofWatch now final) := by
  induction schedule generalizing s with
  | nil => rfl
  | cons item rest ih =>
    rcases item with ⟨id, client, req⟩
    have ⟨reply, next⟩ := Prod.mk.inj (dispatch_no_expiry now s client req)
    simp only [List.map_cons, Redis.runSchedule, SessionTransaction.TimedWatch.step, reply, next]
    exact congrArg (fun (pair : List (Nat × Option Response) × Server) =>
      ((id, some (ofWatchResponse (s.dispatch client req).1)) :: pair.1, pair.2))
      (ih (s.dispatch client req).2)

theorem sweep_no_expiry (now : Lifetime.Millis) (s : SessionTransaction.Watch.Server)
    (db : Nat) (key : Key) :
    (Server.ofWatch now s).sweep db key = ([], Server.ofWatch now s) := by
  simp [Server.sweep]

private theorem notify_empty (timed : TimedSession.Server) (effect : Effect) :
    (Server.ofTimedSession timed).notifyModified effect = Server.ofTimedSession timed := by
  simp [Server.ofTimedSession, Server.notifyModified, Listener.notifyModified,
    SessionTransaction.Watch.Registration.notifyModified]

private theorem fold_notify_empty (timed : TimedSession.Server) (effects : List Effect) :
    effects.foldl Server.notifyModified (Server.ofTimedSession timed) = Server.ofTimedSession timed := by
  induction effects with
  | nil => rfl
  | cons effect rest ih => simpa only [List.foldl_cons, notify_empty] using ih

private theorem sweep_when_live (s : TimedSession.Server) (db : Nat) (key : Key)
    (h : expired (s.database db) .active key = false) : s.sweep db key = s := by
  cases hs : s.session.databases db with
  | none => simp [TimedSession.Server.sweep, TimedSession.Server.database, hs]
  | some entries =>
    have hc : (Lifetime.Database.mk s.now entries |>.cleanup .active key).entries = entries := by
      funext other
      by_cases ho : other = key
      · subst other
        cases he : entries key <;>
          simp [expired, TimedSession.Server.database, hs, he] at h <;>
          simp [Lifetime.Database.cleanup, Lifetime.Database.write, he, h]
      · simp [Lifetime.Database.cleanup, Lifetime.Database.write, ho]
    simp [TimedSession.Server.sweep, TimedSession.Server.database, hs, hc, Session.ServerState.write]
    congr 2
    funext other
    by_cases ho : other = db <;> simp_all

theorem step_transaction_free (s : TimedSession.Server) (id : Nat) (event : TimedSession.Event) :
    let result := step (Server.ofTimedSession s) (ofTimedEvent id event)
    let expected := TimedSession.step s event
    (result.1.1, result.2) = (expected.1.map ofTimedReply, Server.ofTimedSession expected.2) := by
  cases event with
  | advance => rfl
  | request req =>
    rcases req with ⟨client, cmd⟩
    simp only [SessionTransaction.TimedWatch.step, ofTimedEvent, Server.dispatch, liftRequest, Server.dispatchEntries,
      Server.dispatchEntries.dispatch, Server.ofTimedSession, closesWatchScope,
      Transaction.Dispatch.stepWith, Server.executeEntry, TimedSession.step]
    simp only [Bool.false_eq_true, ite_false]
    generalize s.command ⟨client, cmd⟩ = result
    rcases result with ⟨reply, next⟩
    change (some (ofTimedReply reply),
      ((entryEffects s next client cmd reply).foldl Server.notifyModified
        (Server.ofTimedSession next)).setQueue client .idle) = _
    rw [fold_notify_empty]
    simp [Server.setQueue, Server.ofTimedSession]
  | sweep db key =>
    cases h : expired (s.database db) .active key <;>
      simp [ofTimedEvent, SessionTransaction.TimedWatch.step, TimedSession.step, Server.sweep, h,
        Server.ofTimedSession, sweep_when_live s db key]
    exact notify_empty _ _

theorem run_transaction_free (s : TimedSession.Server) (schedule : List (Nat × TimedSession.Event)) :
    let (log, next) := run (Server.ofTimedSession s)
      (schedule.map fun (id, event) => (id, ofTimedEvent id event))
    let (expected, final) := TimedSession.run s schedule
    (log.map (fun op => (op.id, op.resp.1)), next) =
      (expected.map (fun op => (op.id, op.resp.map ofTimedReply)), Server.ofTimedSession final) := by
  induction schedule generalizing s with
  | nil => rfl
  | cons item rest ih =>
    rcases item with ⟨id, event⟩
    have ⟨reply, next⟩ := Prod.mk.inj (step_transaction_free s id event)
    simp only [List.map_cons, Redis.runSchedule, reply, next]
    exact congrArg (fun (pair : List (Nat × Option Response) × Server) =>
      ((id, (TimedSession.step s event).1.map ofTimedReply) :: pair.1, pair.2))
      (ih (TimedSession.step s event).2)

end Silmaril.Proofs.Servers.Redis.SessionTransaction.TimedWatch
