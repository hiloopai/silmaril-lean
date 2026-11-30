module

public import Silmaril.Servers.Redis.SessionTransaction.Watch.Defs
import Silmaril.Proofs.Servers.Redis.SessionTransaction.Watch.Basic

public section

namespace Silmaril.Servers.Redis.SessionTransaction.Watch

/-- The original dispatch embeds with the same reply and complete next state,
including any pending original queue entries. -/
theorem dispatch_no_watch (server : SessionTransaction.Server Store Redis.Command)
    (client : Nat) (request : SessionTransaction.Request Redis.Command) :
    (Server.ofSessionTransaction server).dispatch client (.transaction request) =
      let (reply, next) := server.dispatch client request
      (.transaction reply, Server.ofSessionTransaction next) :=
  Proofs.Servers.Redis.SessionTransaction.Watch.dispatch_no_watch server client request

/-- An original schedule retains occurrence IDs, replies, and the whole final
state under the embedding. -/
theorem run_no_watch (server : SessionTransaction.Server Store Redis.Command)
    (schedule : List (Nat × SessionTransaction.ScheduledRequest Redis.Command)) :
    (Server.ofSessionTransaction server).run
      (schedule.map fun (id, client, request) => (id, client, .transaction request)) =
      let (log, next) := server.run schedule
      (log.map (fun op => ⟨op.id, (op.req.1, .transaction op.req.2), .transaction op.resp⟩),
        Server.ofSessionTransaction next) :=
  Proofs.Servers.Redis.SessionTransaction.Watch.run_no_watch server schedule

/-- A modification invalidates a listening client exactly when its qualified
key is registered. The listener's current SELECT plays no part. -/
theorem notify_listener (server : Server) (client : Nat) (key : WatchedKey)
    (keys : List WatchedKey) (watching : server.watches client = .listening keys) :
    (server.notifyModified key).watches client = .dirty ↔ key ∈ keys := by
  by_cases hit : key ∈ keys <;> simp [Server.notifyModified, Registration.notifyModified, watching, hit]

/-- Clients with no matching registration keep their entire watch state. -/
theorem notify_other (server : Server) (client : Nat) (key : WatchedKey)
    (keys : List WatchedKey) (watching : server.watches client = .listening keys)
    (miss : key ∉ keys) : (server.notifyModified key).watches client = server.watches client := by
  simp [Server.notifyModified, Registration.notifyModified, watching, miss]

/-- Once a watch is invalidated, an admitted entry in MULTI still receives
QUEUED and leaves the pending queue unchanged. -/
theorem queue_after_watch_dirty (server : Server) (client : Nat) (entry : Entry)
    (entries : List Entry) (queueDirty : Bool)
    (active : server.queues client = .multi entries queueDirty)
    (dirty : server.watches client = .dirty) :
    server.dispatchEntries client (.command entry) = (.transaction .queued, server) := by
  simp [Server.dispatchEntries, active, dirty]

/-- An invalidated clean queue executes no entries. The session and peers are
unchanged, and the issuer returns to idle with no watch state. -/
theorem exec_watch_abort (server : Server) (client : Nat)
    (entries : List Entry) (active : server.queues client = .multi entries false)
    (dirty : server.watches client = .dirty) :
    server.dispatch client (.transaction .exec) =
      (.nullExec, (server.setWatch client .empty).setQueue client .idle) := by
  simp [Server.dispatch, Server.dispatchEntries, liftRequest, active, dirty, closesWatchScope]

/-- A queue error takes precedence over watch invalidation and executes no entries. -/
theorem exec_queue_abort (server : Server) (client : Nat)
    (entries : List Entry) (active : server.queues client = .multi entries true) :
    server.dispatch client (.transaction .exec) =
      (.transaction (.error (.execAbort .previousErrors)),
        (server.setWatch client .empty).setQueue client .idle) := by
  simp [Server.dispatch, Server.dispatchEntries, liftRequest, active, closesWatchScope,
    Transaction.Dispatch.stepWith]

end Silmaril.Servers.Redis.SessionTransaction.Watch
