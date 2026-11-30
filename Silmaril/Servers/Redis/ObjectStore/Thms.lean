module

public import Silmaril.Servers.Redis.ObjectStore.Defs
import Silmaril.Servers.ObjectStore.Thms
import Silmaril.Proofs.Servers.Redis.ObjectStore.Bridge

public section

namespace Silmaril.Servers.Redis.ObjectStoreBridge

open Silmaril.Servers.State

/-- The atomic Redis command projects to a register step with the same bytes and next contents. -/
theorem step_agrees (key : Key) (contents : Option Bytes) (req : Request) :
    let redis := Redis.step (Kv.embed (store key contents)) (command key req)
    let object := ObjectStore.registerStep contents req
    projectReply redis.1 = some object.1 ∧ redis.2 = Kv.embed (store key object.2) :=
  Proofs.Servers.Redis.ObjectStoreBridge.step_agrees key contents req

/-- Every admitted execution projects to a legal register run with its occurrence IDs and
final contents. The ID equality ensures the projection dropped no log entries. -/
theorem run_agrees (key : Key) (contents : Option Bytes)
    (schedule : List (Nat × Redis.Command))
    (allowed : ∀ entry ∈ schedule, ∃ req, command key req = entry.2) :
    let redis := Redis.run (Kv.embed (store key contents)) schedule
    ∃ final, Legal ObjectStore.register contents (redis.1.filterMap (projectOp key)) final ∧
      (redis.1.filterMap (projectOp key)).map Op.id = schedule.map Prod.fst ∧
      redis.2 = Kv.embed (store key final) :=
  Proofs.Servers.Redis.ObjectStoreBridge.run_agrees key contents schedule allowed

/-- The Redis execution order explains the projected completed history in real-time order. -/
theorem linearizable_of_concurrent {key : Key} {input : Redis.History}
    {outcome : Redis.Observation} {events : Events} (allowed : AtKey key input)
    (run : Redis.concurrent Redis.Store.empty input outcome)
    (observed : Observes key input outcome events) :
    Linearizable ObjectStore.register (none : Option Bytes) events.history :=
  Proofs.Servers.Redis.ObjectStoreBridge.linearizable_of_concurrent allowed run observed

/-- An observed finite Redis execution from empty belongs to the strong single-key model. -/
theorem strong_of_concurrent {key : Key} {input : Redis.History}
    {outcome : Redis.Observation} {events : Events} (allowed : AtKey key input)
    (run : Redis.concurrent Redis.Store.empty input outcome)
    (observed : Observes key input outcome events) :
    (ObjectStore.strong Bytes).Hists events.history :=
  Proofs.Servers.Redis.ObjectStoreBridge.strong_of_concurrent allowed run observed

/-- The same observed execution is possible in the replicated model for any replica count. -/
theorem replicated_of_concurrent {key : Key} {input : Redis.History}
    {outcome : Redis.Observation} {events : Events} (allowed : AtKey key input)
    (run : Redis.concurrent Redis.Store.empty input outcome)
    (observed : Observes key input outcome events) (others : Nat) :
    (ObjectStore.replicated Bytes others).Hists events.history :=
  ObjectStore.strong_refines_replicated Bytes others _ (strong_of_concurrent allowed run observed)

theorem stale_replicated : (ObjectStore.replicated Bytes 1).Hists staleEvents.history :=
  ObjectStore.stale_replicated_for ([255] : Bytes)

theorem stale_not_strong : ¬ (ObjectStore.strong Bytes).Hists staleEvents.history :=
  fun h => ObjectStore.stale_not_linearizable_for ([255] : Bytes)
    (ObjectStore.strong_linearizable Bytes _ h)

/-- An initially empty Redis instance cannot explain the replicated stale read at any key. -/
theorem stale_not_observed {key : Key} {input : Redis.History} {outcome : Redis.Observation}
    (allowed : AtKey key input) (run : Redis.concurrent Redis.Store.empty input outcome) :
    ¬ Observes key input outcome staleEvents :=
  fun observed => stale_not_strong (strong_of_concurrent allowed run observed)

end Silmaril.Servers.Redis.ObjectStoreBridge
