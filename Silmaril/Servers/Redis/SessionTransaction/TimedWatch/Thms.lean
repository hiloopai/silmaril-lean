module

public import Silmaril.Servers.Redis.SessionTransaction.TimedWatch.Defs
import Silmaril.Proofs.Servers.Redis.SessionTransaction.TimedWatch.Basic
import Silmaril.Proofs.Servers.Redis.SessionTransaction.TimedWatch.Projection

public section

namespace Silmaril.Servers.Redis.SessionTransaction.TimedWatch

open Watch (WatchedKey)

theorem newlyExpired_of_key (s : Server) (client : Nat) (keys : List WatchedKey) (key : WatchedKey)
    (watching : (s.watches client).registration = .listening keys)
    (watched : key ∈ keys) (fresh : key ∉ (s.watches client).stale)
    (elapsed : expired (s.timed.database key.db) .lookup key.key = true) :
    newlyExpired s.timed (s.watches client) = true :=
  Proofs.Servers.Redis.SessionTransaction.TimedWatch.newlyExpired_of_key
    s client keys key watching watched fresh elapsed

/-- A retained watched key that has newly expired prevents a clean EXEC from
running its queue. The preflight preserves every retained entry and emits no
effect. A prior active or passive removal has its own effects. -/
theorem exec_expiry_abort (s : Server) (client : Nat)
    (entries : List Entry) (active : s.queues client = .multi entries false)
    (elapsed : newlyExpired s.timed (s.watches client) = true) :
    s.dispatch client (.transaction .exec) =
      ((.nullExec, []), (s.setWatch client {}).setQueue client .idle) :=
  Proofs.Servers.Redis.SessionTransaction.TimedWatch.exec_expiry_abort s client entries active elapsed

/-- A clean queue also aborts after an earlier notification invalidated a watch.
This result preserves the timed state inherited from that earlier event. -/
theorem exec_watch_abort (s : Server) (client : Nat)
    (entries : List Entry) (active : s.queues client = .multi entries false)
    (dirty : (s.watches client).registration = .dirty) :
    s.dispatch client (.transaction .exec) =
      ((.nullExec, []), (s.setWatch client {}).setQueue client .idle) :=
  Proofs.Servers.Redis.SessionTransaction.TimedWatch.exec_watch_abort s client entries active dirty

/-- Queue error precedence holds even when a watch has been invalidated or a
watched deadline has passed. -/
theorem exec_queue_abort (s : Server) (client : Nat)
    (entries : List Entry) (active : s.queues client = .multi entries true) :
    s.dispatch client (.transaction .exec) =
      ((.transaction (.error (.execAbort .previousErrors)), []),
        (s.setWatch client {}).setQueue client .idle) :=
  Proofs.Servers.Redis.SessionTransaction.TimedWatch.exec_queue_abort s client entries active

/-- Another key in the same DB or the same key in another DB cannot affect a
listener whose registrations and stale marks omit that qualified key. -/
theorem notify_other (s : Server) (client : Nat) (effect : Effect) (keys : List WatchedKey)
    (watching : (s.watches client).registration = .listening keys)
    (miss : effect.key ∉ keys) (notStale : effect.key ∉ (s.watches client).stale) :
    (s.notifyModified effect).watches client = s.watches client :=
  Proofs.Servers.Redis.SessionTransaction.TimedWatch.notify_other s client effect keys watching miss notStale

theorem sweep_other_database (s : Server) (target : Nat) (key : Key) {db : Nat}
    (other : db ≠ target) : (s.sweep target key).2.timed.database db = s.timed.database db :=
  Proofs.Servers.Redis.SessionTransaction.TimedWatch.sweep_other_database s target key other

theorem sweep_other_key (s : Server) (db : Nat) (key other : Key) (different : other ≠ key) :
    ((s.sweep db key).2.timed.database db).bind (fun data => data.entries other) =
      (s.timed.database db).bind (fun data => data.entries other) :=
  Proofs.Servers.Redis.SessionTransaction.TimedWatch.sweep_other_key s db key other different

/-- Each prefix of an executing FIFO ends at the same snapshot it started with. -/
theorem queue_snapshot (s : Server) (client : Nat) (entries : List Entry) :
    (s.executeQueue client entries).2.timed.now = s.timed.now :=
  Proofs.Servers.Redis.SessionTransaction.TimedWatch.queue_snapshot s client entries

/-- Lifting a WATCH request from a deadline-free state preserves its reply and
the full embedded state, including the queued entries and registrations. -/
theorem dispatch_no_expiry (now : Lifetime.Millis) (s : Watch.Server) (client : Nat)
    (req : Watch.Request) :
    let (obs, next) := (Server.ofWatch now s).dispatch client (ofWatchRequest req)
    let (reply, final) := s.dispatch client req
    (obs.1, next) = (ofWatchResponse reply, Server.ofWatch now final) :=
  Proofs.Servers.Redis.SessionTransaction.TimedWatch.dispatch_no_expiry now s client req

/-- Erase the additional effect observations on a lifted WATCH request schedule.
The identified replies agree and the entire final state remains deadline-free. -/
theorem run_no_expiry (now : Lifetime.Millis) (s : Watch.Server)
    (schedule : List (Nat × (Nat × Watch.Request))) :
    let (log, next) := run (Server.ofWatch now s)
      (schedule.map fun (id, client, req) => (id, .request client (ofWatchRequest req)))
    let (expected, final) := s.run schedule
    (log.map (fun op => (op.id, op.resp.1)), next) =
      (expected.map (fun op => (op.id, some (ofWatchResponse op.resp))), Server.ofWatch now final) :=
  Proofs.Servers.Redis.SessionTransaction.TimedWatch.run_no_expiry now s schedule

/-- Clock events preserve the untimed WATCH state under the embedding. -/
theorem advance_no_expiry (now next : Lifetime.Millis) (s : Watch.Server) :
    let start := Server.ofWatch now s
    step start (.advance next) = ((none, []), Server.ofWatch (start.timed.advance next).now s) :=
  rfl

/-- Active attempts in a deadline-free WATCH state have no effects. -/
theorem sweep_no_expiry (now : Lifetime.Millis) (s : Watch.Server) (db : Nat) (key : Key) :
    (Server.ofWatch now s).sweep db key = ([], Server.ofWatch now s) :=
  Proofs.Servers.Redis.SessionTransaction.TimedWatch.sweep_no_expiry now s db key

/-- With empty transaction and WATCH state, a TimedSession schedule preserves
its identified replies and full timed state after erasing effects. -/
theorem run_transaction_free (s : TimedSession.Server) (schedule : List (Nat × TimedSession.Event)) :
    let (log, next) := run (Server.ofTimedSession s)
      (schedule.map fun (id, event) => (id, ofTimedEvent id event))
    let (expected, final) := TimedSession.run s schedule
    (log.map (fun op => (op.id, op.resp.1)), next) =
      (expected.map (fun op => (op.id, op.resp.map ofTimedReply)), Server.ofTimedSession final) :=
  Proofs.Servers.Redis.SessionTransaction.TimedWatch.run_transaction_free s schedule

end Silmaril.Servers.Redis.SessionTransaction.TimedWatch
