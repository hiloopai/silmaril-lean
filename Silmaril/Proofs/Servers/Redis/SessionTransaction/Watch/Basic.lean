module

public import Silmaril.Servers.Redis.SessionTransaction.Watch.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.SessionTransaction.Watch

open Silmaril.Servers Silmaril.Servers.Redis Silmaril.Servers.Redis.SessionTransaction.Watch

@[simp] private theorem lift_watches (server : SessionTransaction.Server Store Redis.Command)
    (client : Nat) : (Server.ofSessionTransaction server).watches client = .empty := rfl

@[simp] private theorem lift_queues (server : SessionTransaction.Server Store Redis.Command)
    (client : Nat) : (Server.ofSessionTransaction server).queues client =
      liftQueue (server.queues client) := rfl

@[simp] private theorem clear_lift (server : SessionTransaction.Server Store Redis.Command)
    (client : Nat) :
    (Server.ofSessionTransaction server).setWatch client .empty = Server.ofSessionTransaction server := by
  simp [Server.ofSessionTransaction, Server.setWatch]

private theorem setQueue_lift (session : Session.ServerState Store)
    (queues : Nat → Transaction.Dispatch.Queue (SessionTransaction.Entry Redis.Command))
    (client : Nat) (queue : Transaction.Dispatch.Queue (SessionTransaction.Entry Redis.Command)) :
    (Server.ofSessionTransaction ⟨session, queues⟩).setQueue client (liftQueue queue) =
      Server.ofSessionTransaction ⟨session, fun id => if id = client then queue else queues id⟩ := by
  unfold Server.setQueue Server.ofSessionTransaction
  congr 1
  funext id
  by_cases h : id = client <;> simp [h]

private theorem fold_notify_lift (server : SessionTransaction.Server Store Redis.Command)
    (keys : List WatchedKey) :
    keys.foldl Server.notifyModified (Server.ofSessionTransaction server) =
      Server.ofSessionTransaction server := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
    have unchanged : (Server.ofSessionTransaction server).notifyModified key =
        Server.ofSessionTransaction server := by
      simp [Server.ofSessionTransaction, Server.notifyModified, Registration.notifyModified]
    simpa only [List.foldl_cons, unchanged] using ih

private theorem executeEntry_lift (server : SessionTransaction.Server Store Redis.Command)
    (client : Nat) (command : SessionTransaction.Command Redis.Command) :
    (Server.ofSessionTransaction server).executeEntry client (.transaction command) =
      let (reply, session) := SessionTransaction.executeWith Redis.step client server.session command
      (reply, Server.ofSessionTransaction { server with session }) := by
  simp only [Server.executeEntry]
  let result := SessionTransaction.executeWith Redis.step client server.session command
  change (result.1, List.foldl Server.notifyModified
    (Server.ofSessionTransaction { server with session := result.2 })
    (entryModifications server.session client command result.1)) = _
  rw [fold_notify_lift]

private theorem executeQueue_lift (server : SessionTransaction.Server Store Redis.Command)
    (client : Nat) (entries : List (SessionTransaction.Entry Redis.Command)) :
    let (log, next) := Server.executeQueue client (Server.ofSessionTransaction server)
      (entries.map liftEntry)
    let (expected, session) := SessionTransaction.executeQueue Redis.step client server.session entries
    (log.map State.Op.resp, next) =
      (expected.map State.Op.resp, Server.ofSessionTransaction { server with session }) := by
  induction entries generalizing server with
  | nil => cases server; rfl
  | cons entry rest ih =>
    rcases entry with ⟨id, command⟩
    simp only [List.map_cons, liftEntry, Redis.runSchedule, executeEntry_lift]
    have tail := ih { server with session :=
      (SessionTransaction.executeWith Redis.step client server.session command).2 }
    simp only at tail
    exact congrArg
      (fun (pair : List (SessionTransaction.Reply Redis.Reply) × Server) =>
        ((SessionTransaction.executeWith Redis.step client server.session command).1 :: pair.1,
          pair.2)) tail

theorem dispatch_no_watch (server : SessionTransaction.Server Store Redis.Command)
    (client : Nat) (request : SessionTransaction.Request Redis.Command) :
    (Server.ofSessionTransaction server).dispatch client (.transaction request) =
      let (reply, next) := server.dispatch client request
      (.transaction reply, Server.ofSessionTransaction next) := by
  simp only [Server.dispatch, Server.dispatchEntries, SessionTransaction.Server.dispatchWith,
    SessionTransaction.dispatchClientWith]
  cases h : server.queues client with
  | idle =>
    cases request <;> simp [h, liftRequest, liftQueue, closesWatchScope,
      Transaction.Dispatch.stepWith, Transaction.Dispatch.Queue.markDirty,
      liftEntry, executeEntry_lift, ← setQueue_lift]
    split <;> simp_all
  | multi entries dirty =>
    have ⟨replies, next⟩ := Prod.mk.inj (executeQueue_lift server client entries.reverse)
    cases dirty <;> cases request <;> simp [h, liftRequest, liftQueue, closesWatchScope,
      Transaction.Dispatch.stepWith, Transaction.Dispatch.Queue.markDirty, ← List.map_reverse,
      liftEntry, replies, next, ← setQueue_lift]
    all_goals split <;> simp_all

theorem run_no_watch (server : SessionTransaction.Server Store Redis.Command)
    (schedule : List (Nat × SessionTransaction.ScheduledRequest Redis.Command)) :
    (Server.ofSessionTransaction server).run
      (schedule.map fun (id, client, request) => (id, client, .transaction request)) =
      let (log, next) := server.run schedule
      (log.map (fun op => ⟨op.id, (op.req.1, .transaction op.req.2), .transaction op.resp⟩),
        Server.ofSessionTransaction next) := by
  induction schedule generalizing server with
  | nil => rfl
  | cons step rest ih =>
    rcases step with ⟨id, client, request⟩
    simp only [List.map_cons, Redis.runSchedule, dispatch_no_watch, ih]

end Silmaril.Proofs.Servers.Redis.SessionTransaction.Watch
