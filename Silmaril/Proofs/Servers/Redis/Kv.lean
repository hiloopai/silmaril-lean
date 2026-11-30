module

public import Silmaril.Servers.Redis.Kv.Defs

public section

namespace Silmaril.Proofs.Servers.Redis

open Silmaril.Servers.Redis

theorem kv_step (store : Kv.Store) (operation : Kv.Operation) :
    step (Kv.embed store) operation.command =
      let result := Kv.step store operation
      (result.1.encode, Kv.embed result.2) := by
  cases operation with
  | read key => cases hk : store key <;> simp [step, Kv.step, Kv.embed, Kv.Operation.command,
      Kv.Reply.encode, hk]
  | put key value =>
    simp only [step, Kv.Operation.command, Kv.step, Kv.Reply.encode, Prod.mk.injEq, true_and]
    funext k
    by_cases h : k = key <;> simp [Store.write, Kv.embed, h]
  | remove key =>
    cases hk : store key <;>
      simp [step, Kv.step, Kv.embed, Kv.Operation.command, Kv.Reply.encode, deleteKeys, hk]
    all_goals
      funext k
      by_cases h : k = key <;> simp [Store.write, Kv.embed, h, hk]

theorem kv_run (store : Kv.Store) (schedule : List (Nat × Kv.Operation)) :
    run (Kv.embed store) (schedule.map fun (id, operation) => (id, operation.command)) =
      Kv.encodeObservation (Kv.run store schedule) := by
  induction schedule generalizing store with
  | nil => rfl
  | cons request rest ih =>
    obtain ⟨id, operation⟩ := request
    simp [runSchedule, kv_step, Kv.encodeObservation, ih]

end Silmaril.Proofs.Servers.Redis
