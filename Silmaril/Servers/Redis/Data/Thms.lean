module

public import Silmaril.Servers.Redis.Data.Legacy.Defs
import Silmaril.Proofs.Servers.Redis.Data.Legacy

public section

namespace Silmaril.Servers.Redis.Data

theorem error_preserves_store {limits : Limits} {store next : Store} {command : Command}
    {reason : Error} (h : step limits store command = (.error reason, next)) : next = store :=
  Proofs.Servers.Redis.Data.error_preserves_store h

namespace Legacy

theorem embedStore_injective : Function.Injective embedStore :=
  Proofs.Servers.Redis.Data.embedStore_injective

theorem embedReply_injective : Function.Injective embedReply :=
  Proofs.Servers.Redis.Data.embedReply_injective

/-- Each legacy command gives the embedded reply and exactly the embedded resulting store. -/
theorem step_agrees (limits : Limits) (store : Redis.Store) (command : Redis.Command) :
    step limits (embedStore store) (embedCommand command) =
      let result := Redis.step store command
      (embedReply result.1, embedStore result.2) :=
  Proofs.Servers.Redis.Data.step_agrees limits store command

/-- The embedding preserves all occurrence IDs, command order, replies and the final store. -/
theorem run_agrees (limits : Limits) (store : Redis.Store) (schedule : List (Nat × Redis.Command)) :
    run limits (embedStore store) (embedSchedule schedule) =
      embedObservation (Redis.run store schedule) :=
  Proofs.Servers.Redis.Data.run_agrees limits store schedule

end Legacy

end Silmaril.Servers.Redis.Data
