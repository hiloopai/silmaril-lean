module

public import Silmaril.Servers.Redis.SessionTransaction.TimedWatch.Defs
import Silmaril.Servers.Redis.TimedSession.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.SessionTransaction.TimedWatch

open Silmaril.Servers Silmaril.Servers.Redis
open Silmaril.Servers.Redis.SessionTransaction.TimedWatch
open Silmaril.Servers.Redis.SessionTransaction.Watch (WatchedKey)

theorem newlyExpired_of_key (s : Server) (client : Nat) (keys : List WatchedKey) (key : WatchedKey)
    (watching : (s.watches client).registration = .listening keys)
    (watched : key ∈ keys) (fresh : key ∉ (s.watches client).stale)
    (elapsed : expired (s.timed.database key.db) .lookup key.key = true) :
    newlyExpired s.timed (s.watches client) = true := by
  rw [newlyExpired, watching, List.any_eq_true]
  exact ⟨key, watched, by simp [fresh, elapsed]⟩

theorem exec_expiry_abort (s : Server) (client : Nat)
    (entries : List Entry) (active : s.queues client = .multi entries false)
    (elapsed : newlyExpired s.timed (s.watches client) = true) :
    s.dispatch client (.transaction .exec) =
      ((.nullExec, []), (s.setWatch client {}).setQueue client .idle) := by
  cases h : (s.watches client).registration <;>
    simp [Server.dispatch, liftRequest, Server.dispatchEntries, active, h, elapsed, closesWatchScope]

theorem exec_watch_abort (s : Server) (client : Nat)
    (entries : List Entry) (active : s.queues client = .multi entries false)
    (dirty : (s.watches client).registration = .dirty) :
    s.dispatch client (.transaction .exec) =
      ((.nullExec, []), (s.setWatch client {}).setQueue client .idle) := by
  simp [Server.dispatch, liftRequest, Server.dispatchEntries, active, dirty, closesWatchScope]

theorem exec_queue_abort (s : Server) (client : Nat)
    (entries : List Entry) (active : s.queues client = .multi entries true) :
    s.dispatch client (.transaction .exec) =
      ((.transaction (.error (.execAbort .previousErrors)), []),
        (s.setWatch client {}).setQueue client .idle) := by
  simp [Server.dispatch, liftRequest, Server.dispatchEntries, active, closesWatchScope,
    Server.dispatchEntries.dispatch, Transaction.Dispatch.stepWith, observed]

theorem notify_other (s : Server) (client : Nat) (effect : Effect) (keys : List WatchedKey)
    (watching : (s.watches client).registration = .listening keys)
    (miss : effect.key ∉ keys) (notStale : effect.key ∉ (s.watches client).stale) :
    (s.notifyModified effect).watches client = s.watches client := by
  simp [Server.notifyModified, Listener.notifyModified, notStale, watching,
    SessionTransaction.Watch.Registration.notifyModified, miss]
  rw [← watching]

theorem sweep_other_database (s : Server) (target : Nat) (key : Key) {db : Nat}
    (other : db ≠ target) : (s.sweep target key).2.timed.database db = s.timed.database db := by
  unfold Server.sweep
  split
  · exact TimedSession.sweep_other_database s.timed target key other
  · rfl

theorem sweep_other_key (s : Server) (db : Nat) (key other : Key) (different : other ≠ key) :
    ((s.sweep db key).2.timed.database db).bind (fun data => data.entries other) =
      (s.timed.database db).bind (fun data => data.entries other) := by
  unfold Server.sweep
  split
  · change ((s.timed.sweep db key).database db).bind _ = _
    unfold TimedSession.Server.sweep
    split
    · rfl
    · rename_i data h
      have cleanup : (data.cleanup .active key).entries other = data.entries other := by
        simp [Lifetime.Database.cleanup, Lifetime.Database.write, different]
      simp [TimedSession.Server.database, Session.ServerState.write] at h ⊢
      cases hd : s.timed.session.databases db <;> simp [hd] at h
      subst data
      exact cleanup
  · rfl

private theorem notify_fold_timed (s : Server) (effects : List Effect) :
    (effects.foldl Server.notifyModified s).timed = s.timed := by
  induction effects generalizing s with
  | nil => rfl
  | cons effect rest ih => exact ih (s.notifyModified effect)

theorem entry_snapshot (s : Server) (client : Nat) (entry : QueuedCommand) :
    (s.executeEntry client entry).2.timed.now = s.timed.now := by
  cases entry with
  | unwatch => rfl
  | transaction cmd =>
    cases cmd with
    | handlerError => rfl
    | session cmd =>
      simp only [Server.executeEntry]
      generalize ht : s.timed.command ⟨client, cmd⟩ = result
      rcases result with ⟨reply, next⟩
      rw [notify_fold_timed]
      exact (congrArg (fun r : TimedSession.Reply × TimedSession.Server => r.2.now) ht).symm

theorem queue_snapshot (s : Server) (client : Nat) (entries : List Entry) :
    (s.executeQueue client entries).2.timed.now = s.timed.now := by
  induction entries generalizing s with
  | nil => rfl
  | cons entry rest ih =>
    simp only [Server.executeQueue, Redis.runSchedule]
    rw [ih]
    exact entry_snapshot s client entry.2

end Silmaril.Proofs.Servers.Redis.SessionTransaction.TimedWatch
