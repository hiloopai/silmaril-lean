module

public import Silmaril.Servers.Redis.Kv.Defs
import Silmaril.Proofs.Servers.Redis.Kv

public section

namespace Silmaril.Servers.Redis.Kv

/-- Redis agrees with abstract KV on a string-only store and a translated operation. -/
theorem step_agrees (store : Store) (operation : Operation) :
    Redis.step (embed store) operation.command =
      let result := step store operation
      (result.1.encode, embed result.2) :=
  Proofs.Servers.Redis.kv_step store operation

/-- The agreement extends to every mixed KV schedule, preserving IDs, replies and stores. -/
theorem run_agrees (store : Store) (schedule : List (Nat × Operation)) :
    Redis.run (embed store) (schedule.map fun (id, operation) => (id, operation.command)) =
      encodeObservation (run store schedule) :=
  Proofs.Servers.Redis.kv_run store schedule

end Silmaril.Servers.Redis.Kv
